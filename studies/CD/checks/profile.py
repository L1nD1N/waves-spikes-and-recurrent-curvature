"""Exact pointwise curvature computations from the resolving metric and the
spatial Gauss and Codazzi equations. No numerical limits or sampled fits."""
from functools import lru_cache
from itertools import combinations
from sympy import (
    I, Matrix, Rational, symbols, sqrt, cosh, tanh, exp, diff, factor,
    LeviCivita, simplify, zeros,
)
import json

t, u = symbols('t u', real=True)
d = symbols('d', positive=True)
pairs = list(combinations(range(4), 2))
D = range(4)


def check(a, b=0):
    residual = simplify(factor(a - b))
    if residual != 0:
        raise ArithmeticError(str(residual))
    return str(b)


def metric():
    h = exp(-t)*cosh(d*t)
    F = exp(-(d**2+3)*t/2)*(u**2+h**2)
    A = h/(u**2+h**2)
    Q = u**2*(tanh(d*t)-1/d) + d*(exp(-2*t)-1)/2
    return Matrix([[-F,0,0,0], [0,F*exp(2*t)/d**2,0,0],
                   [0,0,A,A*Q], [0,0,A*Q,A*Q**2+exp(-2*t)/A]])


def tensor_check(at_center):
    # Evaluate derivatives of the metric first. Compute all contractions
    # independently of the three-dimensional electric and magnetic arrays.
    g = metric()
    zero = zeros(4)
    subst = {t:0,u:0} if at_center else {t:0,d:sqrt(3)}

    @lru_cache(None)
    def jet(*indices):
        if any(i>1 for i in indices):
            return zero
        B = g
        for i in indices:
            B = B.diff((t,u)[i])
        return B.subs(subst).applyfunc(factor)

    def g2(a,b,i,j,k):
        return jet(*sorted((i,j)+k))[a,b]

    @lru_cache(None)
    def gamma(a,b,k):
        return Matrix([(jet(*sorted((b,)+k))[r,a]+jet(*sorted((a,)+k))[r,b]
                         -jet(*sorted((r,)+k))[a,b])/2 for r in D])

    inv = jet().inv().applyfunc(factor)
    # Choose epsilon^{0123} positive.
    vol = d if at_center else sqrt(3)/(u**2+1)
    check(vol**2 * (-jet().det()), 1)
    eps = Matrix(6,6,lambda a,b: vol*LeviCivita(*pairs[a],*pairs[b]))

    def compound(P,Q):
        return Matrix(6,6,lambda i,j:
            P[pairs[i][0],pairs[j][0]]*Q[pairs[i][1],pairs[j][1]]
            - P[pairs[i][0],pairs[j][1]]*Q[pairs[i][1],pairs[j][0]])

    def curv(k=()):
        dInv = -inv * jet(*k) * inv if k else zero

        def prod(a,b,c,e):
            left,right=gamma(a,b,()),gamma(c,e,())
            if not k:
                return (left.T*inv*right)[0]
            return (gamma(a,b,k).T*inv*right + left.T*dInv*right + left.T*inv*gamma(c,e,k))[0]

        def comp(a,b,c,e):
            return factor((g2(a,e,b,c,k)+g2(b,c,a,e,k)-g2(b,e,a,c,k)
                           -g2(a,c,b,e,k))/2+prod(b,c,a,e)-prod(b,e,a,c))

        return Matrix(6,6,lambda i,j:comp(*pairs[i],*pairs[j]))

    R = curv()
    M = compound(inv,inv)
    B = (R*M).applyfunc(factor)
    S = R*eps
    K = factor(4*(B*B).trace())
    P = factor(4*(B*S).trace())
    for i in D:
        for j in D:
            def ricci(a,b):
                if a==i or b==j:
                    return 0
                x,y = pairs.index(tuple(sorted((a,i)))),pairs.index(tuple(sorted((b,j))))
                return inv[a,b]*R[x,y]*(1 if (a<i)==(b<j) else -1)
            check(sum(ricci(a,b) for a in D for b in D))

    if not at_center:
        return K,P

    def deriv(direction):
        dR = curv((direction,))
        dInv = -inv*jet(direction)*inv
        dM = compound(inv,dInv)+compound(dInv,inv)
        deps = -eps*(inv*jet(direction)).trace()/2
        dB = dR*M+R*dM
        return factor(8*(dB*B).trace()), factor(4*(dB*S+B*(dR*eps+R*deps)).trace())

    Kt,Pt = deriv(0)
    Ku,Pu = deriv(1)
    check(K,(d**6+61*d**4+67*d**2+63)/4)
    check(Kt,(d**8+56*d**6+326*d**4+328*d**2+441)/4)
    check(Pu,-(d**6+88*d**4+109*d**2+90))
    check(P)
    check(Ku)
    check(Pt)
    return dict(K=str(K), Kt=str(Kt), Pu=str(Pu),
                at_three=[int(v.subs(d,3)) for v in (K,Kt,Pu)])

x,y,z,w,v = symbols('X Y Z W v', real=True)
dx,dy,dz,dw = symbols('DX DY DZ DW', real=True)


def gauss():
    # N = 0. h is the positive-sign second form, scaled by the lapse.
    # c[i,j,k] is the corresponding spatial bracket with output k.
    h = Matrix([[ -(x*x+y*y+z*z+w*w)/4-x/2,0,0],
                 [0,x/2,y/2], [0,y/2,-1-x/2]])
    c = {(0,1,1):-z/2, (0,2,1):-w, (0,2,2):z/2}
    for (i,j,k),value in list(c.items()):
        c[j,i,k] = -value
    def bracket(i,j,k):
        return c.get((i,j,k),0)
    def conn(i,j,k):
        return (bracket(i,j,k)-bracket(j,k,i)+bracket(k,i,j))*Rational(1,2)
    def scaled(i,g):
        if i!=0:
            return 0
        gradient=sum(diff(g,a)*b for a,b in zip((x,y,z,w),(dx,dy,dz,dw)))
        return gradient+(x*z+y*w+z)*g/2
    labels=range(3)
    def ric(j,k):
        return sum(scaled(i,conn(j,k,i))-scaled(j,conn(i,k,i)) for i in labels)+sum(
            conn(j,k,l)*conn(i,l,i)-conn(i,k,l)*conn(j,l,i)
            -bracket(i,j,l)*conn(l,k,i) for i in labels for l in labels)
    def curl(i,j):
        return sum(LeviCivita(i,a,b)*(scaled(a,h[b,j])-sum(
            conn(a,b,l)*h[l,j]+conn(a,j,l)*h[b,l] for l in labels
        )) for a in labels for b in labels)
    E = (Matrix(3,3,ric)+h.trace()*h-h*h).applyfunc(factor)
    B = Matrix(3,3,curl).applyfunc(factor)
    if E!=E.T or B!=B.T:
        raise ArithmeticError("asymmetric")
    check(E.trace())
    check(B.trace())
    return E,B


def rotation(E,B):
    # At the escaping frame the scaled spatial derivative is exactly
    # the derivative of the rotated jet times the incident speed v.
    X=(1-u*u)/(1+u*u)
    W=-2*u/(1+u*u)
    Y=-v*X
    Z=v*W
    T=[X,Y,Z,W]
    jet=dict(zip((x,y,z,w,dx,dy,dz,dw),T+[v*diff(a,u) for a in T]))
    for b in (1,-1):
        a,bm=[arr.subs(jet).subs(v,b*sqrt(3)).applyfunc(factor) for arr in (E,B)]
        K=factor(8*(a*a-bm*bm).trace())
        P=factor(16*(a*bm).trace())
        check(K,6*(u**8-26*u**6+460*u**4-502*u**2+35)/(1+u**2)**4)
        check(P,12*u*(u**6-85*u**4+323*u**2-103)/(1+u**2)**4)
    check(diff(P/K,u).subs(u,0),-Rational(206,35))
    j=1+x
    special={w:0,z:0,x:j,y:-v,dx:0,dw:-2*j*v,dy:0,dz:-2*v*v}
    e,m=(a.subs(special,simultaneous=True) for a in (E,B))
    poly=factor(8*(e*e-m*m).trace()).subs(v,sqrt(3-x*x))
    check(poly,6*(2*x+5)*(4*x+7))
    check(20-6*diff(poly,x).subs(x,0)/210,Rational(496,35))
    return K,P


def limiting_wall(E,B):
    wall={y:0,z:0,dx:0,dy:0,dz:0,dw:0}
    E,B=E.subs(wall),B.subs(wall)
    K=factor(8*(E*E-B*B).trace())
    P=factor(16*(E*B).trace())
    R=P/K
    speed=-w*w*diff(R,x)+x*w*diff(R,w)
    for W in (Rational(3,2),-Rational(3,2)):
        ev={x:0,w:W}
        check(K.subs(ev),-Rational(441,256))
        D0=Rational(48,25)
        C0=2+W**2/2
        check(-12*D0*C0/W*speed.subs(ev),-Rational(172257552,2401))
    X=-4-2*sqrt(3)
    check(K.subs({w:0,x:X}),9312+5376*sqrt(3))
    check(-4*12*2*X*diff(R,w).subs({w:0,x:X}),-96)
    # First variation at the central zero of the narrow spike.
    A=(E+I*B).subs({x:v*(1-u*u)/(1+u*u),w:2*v*u/(1+u*u)})
    det=A.det()
    tr=(A*A).trace()
    q=54*det**2/tr**3
    slope=factor(diff(q,u).subs(u,0)/I)
    check(slope,108*v**2*(v-2)**2*(v+1)*(v+4)/(v*v+2*v+4)**4)
    return dict(capture_wedge=-96,return_wedge="-172257552/2401",narrow_slope=str(slope))


def main():
    pulse=tensor_check(True)
    km,pm=tensor_check(False)
    E,B=gauss()
    K,P=rotation(E,B)
    check(km*(1+u*u)**2,K)
    check(pm*(1+u*u)**2,P)
    profile=dict(F=str(K),G=str(P),values=[[i,int(K.subs(u,i)),int(P.subs(u,i))] for i in (-1,0,1)])
    print(json.dumps(dict(profile=profile,wall=limiting_wall(E,B),pulse=pulse,
                         check="pointwise and rational identities only"),indent=2))


if __name__=="__main__":
    main()

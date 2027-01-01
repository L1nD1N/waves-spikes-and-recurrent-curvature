"""Gauss and Codazzi polynomials in the tilted areal variables."""
from itertools import product
import sympy as sp

X,Y,Z,W,V = sp.symbols("X Y Z W v", real=True)
U = (X,Y,Z,W)
D = sp.symbols("DX DY DZ DW", real=True)
# V is signed sqrt(N). The only spatial lapse derivative is A on leg 1.
A = -(X*Z+Y*W+Z)/2
EV = -(X*Z+Y*W)*V/2

def derivative(p):
    p = sp.sympify(p)
    return sum(sp.diff(p,x)*dx for x,dx in zip(U,D)) + sp.diff(p,V)*EV

def leg(i,p):
    return derivative(p) - A*p if i==0 else 0

def eval_pair():
    ids = range(3)
    c = sp.MutableDenseNDimArray.zeros(3,3,3)
    c[0,1,1], c[0,2,1], c[0,2,2] = -Z/2,-W,Z/2
    for i,j in product(ids,repeat=2):
        c[1,i,j] = -c[i,1,j] if i==0 else 0
        c[2,i,j] = -c[i,2,j] if i==0 else 0
    G = sp.MutableDenseNDimArray.zeros(3,3,3)
    for i,j,k in product(ids,repeat=3):
        G[i,j,k] = (c[i,j,k]-c[j,k,i]+c[k,i,j])/2
    def rc(j,k):
        return sum(leg(i,G[j,k,i])-leg(j,G[i,k,i]) + sum(
            G[j,k,l]*G[i,l,i]-G[i,k,l]*G[j,l,i]-c[i,j,l]*G[l,k,i]
            for l in ids) for i in ids)
    j=-(sum(x*x for x in U)+V*V)/4-X/2
    K = sp.Matrix([[j,0,-V/2],[0,X/2,Y/2],[-V/2,Y/2,-1-X/2]])
    def cov(i,l,j):
        return leg(i,K[l,j])-sum(G[i,l,k]*K[k,j]+G[i,j,k]*K[l,k] for k in ids)
    def curl(i,j):
        a,b = (i+1)%3,(i+2)%3
        return cov(a,b,j)-cov(b,a,j)
    E = (sp.Matrix(3,3,rc)+K.trace()*K-K*K).applyfunc(sp.factor)
    B = sp.Matrix(3,3,curl).applyfunc(sp.factor)
    return E,B

def closed_pair():
    """Compact expressions used in Transition.CurvedBase."""
    X1,Y1,Z1,W1 = D
    u,b,d = Z/2,X/2,-1-X/2
    j = -(sum(x*x for x in U)+V*V)/4-X/2
    def sym(a,b,c,r,s,t):
        return sp.Matrix([[a,t,s],[t,b,r],[s,r,c]])
    el = sym(-2*u**2-W**2/2-j-V**2/4,
             W**2/2-Z1/2+A*u+b*(j+d)-Y**2/4,
             -W**2/2+Z1/2-A*u+d*(j+b)-Y**2/4-V**2/4,
             -W1/2+A*W/2-W*Z/2+j*Y/2, -X*V/4, Y*V/4)
    mag = sym(W*(b-d)/2-Z*Y/2,
              W*(j-2*b+d)/2+(u+A)*Y/2-Y1/2,
              W*(b-j)/2+(u-A)*Y/2+Y1/2,
              (4*X1+W**2*Z+2*W*X*Y-2*W*Y+3*X**2*Z+6*X*Z+
               Y**2*Z+Z**3+Z*V**2)/8, -W*V/4, -Z*V/4)
    return el,mag

def check():
    for label,L,formula in zip(("electric","magnetic"),eval_pair(),closed_pair()):
        if sp.expand(L.trace()) != 0:
            raise AssertionError(label+" trace")
        for r,k in product(range(3),repeat=2):
            if sp.expand(L[r,k]-L[k,r]) != 0:
                raise AssertionError((label,"skew",r,k))
            if sp.expand(L[r,k]-formula[r,k]) != 0:
                raise AssertionError((label,"component",r,k))
        print(label,"PASS (9 components)")
        print("trace",sp.expand(L.trace()))
        print("skew",(L-L.T).applyfunc(sp.expand))
        for i,k in ((0,0),(1,1),(2,2),(1,2),(2,0),(0,1)):
            print(i,k,L[i,k])

if __name__ == "__main__":
    check()


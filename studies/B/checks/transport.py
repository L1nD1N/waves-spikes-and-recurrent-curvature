"""Cross-check a global quotient and a full eight-amplitude evolution.

The checks compare finite cuts only. A single event family is used with
two changes of sign of the curvature wall and no coordinate reset.
"""
from math import sqrt, exp
import json
import numpy as np
from scipy.integrate import solve_ivp

J = np.eye(4)[[2, 3, 0, 1]]
I = np.eye(4)
norm = np.linalg.norm

def history(t, y):
    x,z,r,b,n,a = y[:6]
    S = n*n+a*a
    return np.array([2*S*x-6*b*b+8*n*n, 2*S*z+6*r*r-4*n*n-3*a*a,
                     (2*S-x-2*z)*r, (2*S+2*x+z)*b-4*n*a, -2*(1-S+x)*n+3*b*a,
                     (-2+2*S+z)*a, 2*S, a*a/(2-z)])

def wall(t,y):
    return y[0]+1
wall.direction=1

def fields(y):
    x,z,r,b,n,a = y[:6]
    d = 2-z
    return 2/(d*d-a*a)*np.array([-d*(1+x)+2*a*a,sqrt(3)*(d*b-a*n),
                                   a*(1+x-2*d),sqrt(3)*(d*n-a*b)])

class Cut:
    def __init__(self,y):
        x,z,r,b,n,a,S,phi = y
        d=2-z
        H=d*d-a*a
        self.S,self.phi = S,phi
        self.g = H/d
        self.e = e = a/d
        self.N = N = 12*r*r/H
        self.U = U = fields(y)
        X,Y,Z,W = U
        self.B = fields(y+1j*1e-20*history(0,y)).imag/(1e-20*self.g)
        self.M = M = 1-U@U/4+N/4
        self.R = R = 4+X-2*M
        self.L = N/2-1
        self.F = np.array([[N/2,2*Y,0,-2*W],[-Y,N/2-1-X,W,Z],
                           [0,0,N/2-1,0],[W,-Z,-Y,N/2+X]])
        self.C = (W+e*Y)*d*d/(R*H*H)
        self.Q = (W*W+e*e*Z*Z)*d*d/(W*H*H)
        self.speed = a*a/d

    def lift(self,w,f):
        e=self.e
        X,Y,Z,W = self.U
        b = -((J@self.U+e*self.U)@f)/(e*(2*w-self.N))
        p = (f[2]+e*f[0])/(w*e)
        q = (f[3]+e*f[1]-(W+e*Y)*p)/((w+3)*e)
        return np.vstack((f,b,b*0,p,q))

    def observe(self,w,v):
        X,Y,Z,W = self.U
        u,g,l,p,q=v[:4],*v[4:]
        dt=(p-2*g)/self.R
        B=self.B
        return (np.array([u[0]-B[0]*dt,u[3]-B[3]*dt,g-self.M*dt,l-(w+self.L)*dt]),
                np.array([p,u[0],u[3],g])+np.outer([X+4,B[0],B[3],self.M],self.e*q/W))

    def full(self,w,v):
        X,Y,Z,W=self.U
        u,g,l,p,q=v[:4],*v[4:]
        e=self.e
        vdot=np.linalg.solve(I+e*J,w*e*J@u+self.F@u+self.N*np.outer(self.U,g)
                             -e*np.outer(J@self.B,l))
        return self.g*np.vstack((vdot, -self.U@u/2+self.N*g/2,self.N*g,u[0],
                                 (1+X)*q+u[1]-Y*p))

    def reduced(self,w,f):
        e=self.e
        b=self.lift(w,f)[4]
        lower=(I-e*J)@(self.F@f+self.N*np.outer(self.U,b))/(1-e*e)
        return self.g*(w*e*J@f/(1-e*e)+lower-self.N*np.outer(self.B,b)/(w+self.L))

def relative(x,y):
    return norm(x-y)/max(1.,norm(y))

def run():
    d,a,r=.75,.22,.50
    h=d*(3-d)/3-r*r-a*a
    n=sqrt((h+sqrt(h*h-a*a))/2)
    y0=[-1,2-d,r,a/(2*n),n,a,0,0]
    kw=dict(method="DOP853",rtol=3e-13,atol=2e-15,max_step=.025)
    bg=solve_ivp(history,(0,8),y0,dense_output=True,events=wall,**kw)
    assert bg.success
    cuts=bg.t_events[0][:3]
    assert len(cuts)==3
    states=[Cut(bg.sol(t)) for t in cuts]
    data=bg.sol(cuts)
    assert (data[4,:-1]*data[4,1:]<0).all()
    result=dict(times=cuts.tolist(),wall=data[4].tolist(),clock=data[6].tolist(),tests=[])
    for k in (.125,1.,-1.,7.):
        w=1j*k
        def step(t,y):
            c=Cut(bg.sol(t))
            return np.r_[c.full(w,y[:32].reshape(8,4)).ravel(),
                         c.reduced(w,y[32:].reshape(4,4)).ravel()]
        start=np.r_[states[0].lift(w,I).ravel(),I.ravel()]
        traj=solve_ivp(step,(0,cuts[-1]),start,t_eval=cuts,**kw)
        assert traj.success
        init=states[0].observe(w,start[:32].reshape(8,4))
        for i in [1,2]:
            c=states[i]
            v=traj.y[:32,i].reshape(8,4)
            f=traj.y[32:,i].reshape(4,4)
            fv=v[:4]-np.outer(c.B,v[5])/(w+c.L)
            signals=c.observe(w,v*np.exp(w*c.phi))
            alt=c.observe(w,c.lift(w,f))
            errors=[relative(fv*np.exp(w*c.phi),f)]
            determinants=[]
            for old,new,other,ratio in zip(init,signals,alt,
                                            [c.C/states[0].C,c.Q/states[0].Q]):
                T=np.linalg.solve(old.T,new.T).T
                exact=exp(2*c.S)*ratio
                det=np.linalg.det(T)
                errors.extend([relative(new,other),abs(det/exact-1)])
                determinants.append(dict(real=det.real,imaginary=det.imag,formula=exact,
                                         singular_values=np.linalg.svd(T,compute_uv=False).tolist()))
            result['tests'].append(dict(k=k,cut=i,errors=errors,observations=determinants))
    result['max_error']=max(max(t['errors']) for t in result['tests'])
    print(json.dumps(result,indent=2))
    if not result['max_error']<1e-6:
        raise ArithmeticError('finite-cut discrepancy')

if __name__=='__main__':
    run()


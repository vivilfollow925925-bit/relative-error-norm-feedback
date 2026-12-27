"""Independent floating-point checks for one-step bounds and block stopping."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import math
from collections import Counter
import numpy as np

def certs(seed):
    rng=np.random.default_rng(seed)
    n=150000
    dot=lambda x,y:np.sum(x*y,1)
    unit=lambda v:v/np.linalg.norm(v,axis=1,keepdims=True)
    g=unit(rng.normal(size=(n,4)))
    dlt=rng.uniform(0,.1396805,n)
    err=unit(rng.normal(size=(n,4)))*(rng.uniform(.9,1,n)*dlt)[:,None]
    y=g+err
    Q=dot(y,y)
    # Every Z in the cocoercive diameter ball. Half of the cases are boundary points.
    u=unit(rng.normal(size=(n,4)))
    z=(y+u*(np.sqrt(Q)*np.where(np.arange(n)%2,1,rng.uniform(0,1,n)))[:,None])/2
    nxt=g-z
    Gn=dot(nxt,nxt)
    dd=2*dot(nxt,y)+dot(z,z)
    kap=1-5*dlt**2
    raw=dd-Q-kap+2*(1-Gn)
    sq=dot(z-2*err,z-2*err)+5*(dlt**2-dot(err,err))+2*(dot(z,y)-dot(z,z))
    assert np.max(np.abs(raw-sq))<2e-13
    d=1+dlt
    eps=1-dlt
    p=d*eps
    for t in [2*d/eps,2*p/(eps**2+np.sqrt(eps**4-4*dlt*p))]:
        assert np.min(dd+t*(1-Gn)-2*Q/d)>-1e-12
    assert np.min(raw)>-1e-12
    # Give D-D' the lower interpolation value at each variable length as well.
    h=rng.random(n)
    z=h[:,None]*z
    g2=g-z
    dd=2*h*dot(g2,y)+dot(z,z)
    assert np.min(dd-h*eps*(1+dot(g2,g2)))>-1e-12
    print("one-step cases",n,"max residual",np.max(np.abs(raw-sq)))

def finite(seed):
    rng=np.random.default_rng(seed)
    events=Counter()
    ratio=0.
    n=4096
    l,m,K=64,16,12
    for delta in [0,.01,.05,.1,.139,.2]:
        d,eps,p,kap=1+delta,1-delta,1-delta**2,1-5*delta**2
        zz=eps/d
        N0=n-K*m-l
        R=1.6
        V=(1+2/m)*((n+1)/(m+1))**(5*delta**2)
        W=1+2/(p*l)
        xi=kap/(d*d*V)
        cond=K*(1-1/R)/(1-R**(-K)) > zz**(-2)*(1+2/m)*((K*m+1)/(m+1))**(5*delta**2)
        assert cond
        # 128 simultaneous independent trajectories, 4-dimensional capped quadratics.
        reps=128
        cap=rng.uniform(.1,2,(reps,4))
        x=rng.normal(size=cap.shape)*n
        x[:32]=cap[:32]*n*d*rng.uniform(1,1.01,(32,1))
        D=np.where(abs(x)<=cap,x*x,2*cap*abs(x)-cap**2).sum(1)
        q=np.empty((reps,n))
        g2=np.empty((reps,n+1))
        g=x.clip(-cap,cap)
        g2[:,0]=(g*g).sum(1)
        for i in range(n):
            e=rng.normal(size=g.shape)
            e/=np.linalg.norm(e,axis=1,keepdims=True)
            e[:32]=g[:32]/np.maximum(np.sqrt(g2[:32,i:i+1]),1e-300)
            y=g+(delta*np.sqrt(g2[:,i:i+1]))*e
            q[:,i]=(y*y).sum(1)
            x-=y
            g=x.clip(-cap,cap)
            g2[:,i+1]=(g*g).sum(1)
        assert np.all(np.cumsum(q+kap*g2[:,:-1],axis=1)[:,-1] <= D+2*g2[:,0]+1e-8)
        for rho in [1,1.05,1.3,3,math.inf,.99*R*d*d*V/(eps*eps)]:
            d0=np.zeros_like(D) if math.isinf(rho) else D/rng.uniform(1,rho,reps)
            if rho==.99*R*d*d*V/(eps*eps):
                d0=D/rho
            a,b=1/(xi+R/rho),d*d*V/(eps*eps+kap)
            T=R*W/N0*min(a,b)
            for j in range(reps):
                for i in range(n):
                    if rho<math.inf and q[j,i]<=T*d0[j]:
                        events["I"]+=1
                        break
                    if i>=n-(K-1)*m:
                        start=n-K*m+((i-n+K*m)//m)*m
                        if q[j,i]<=R*q[j,start-m:start].mean():
                            events["IIa" if a<b else "IIb"]+=1
                            break
                else:
                    raise AssertionError("no hit")
                ratio=max(ratio,g2[j,i]*eps**2/(D[j]*T))
                assert g2[j,i]<=T*D[j]/eps**2+1e-8
    print("block trajectories",sum(events.values()),events,"largest ratio",ratio)

def limits():
    worst=0.
    for exponent in range(3,15):
        delta=2.**(-exponent)
        d,eps,kap=1+delta,1-delta,1-5*delta**2
        z=eps/d
        K=math.ceil(delta**(-2))
        R=1+delta**2
        lhs=K*(1-1/R)/(1-R**(-K))
        rhs=z**-2*K**(5*delta**2)
        if exponent>=4:
            assert lhs>rhs
        V=delta**(-20*delta**2)
        for logrho in [0,delta,2*delta,3*delta,4*delta,5*delta,1,math.inf]:
            u=min(logrho,2*math.log(1/z))
            low=1+(1-math.exp(-eps*u/2))/z
            high=(2/d)*R/(1-K*delta**4)*min(1/(kap/(d*d*V)+R*math.exp(-logrho)),
                                             d*d*V/(eps**2+kap))
            wanted=1+min(logrho/2,2*delta)
            if exponent>=4:
                assert low<=high+1e-10
                worst=max(worst,max(abs(low-wanted),abs(high-wanted))/(delta**2*math.log(1/delta)))
    print("largest scaled envelope remainder",worst)

if __name__=="__main__":
    certs(1341)
    finite(1141)
    limits()

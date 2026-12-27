"""Exact rational tests of private prefixes and deterministic stopping.

Uses the Python standard library. Run with assertions enabled.
"""
from fractions import Fraction as F
from random import Random
from collections import Counter

zero=F(0)
one=F(1)
counts=Counter()

def norm(v):
    return sum((t*t for t in v),zero)

def grad(x):
    return tuple(min(c,t) for t,c in zip(x,(1,2,3)))

def gap(x):
    return sum((2*u*v-u*u for u,v in zip(grad(x),x)),zero)

def report(g,d,j,previous,mode):
    # Three rational orthogonal transformations, one chosen from observed history.
    if mode==0:
        v=g
    elif mode==1:
        v=tuple(-t for t in g)
    else:
        v=(g[1],-g[2],g[0]) if (j+sum(previous,zero))%2<1 else (-g[1],g[0],g[2])
    y=tuple(u+d*t for u,t in zip(g,v))
    assert norm(tuple(u-t for u,t in zip(y,g)))==d*d*norm(g)
    return y

def path(x,steps,delta,mode):
    G=[norm(grad(x))]
    Q=[]
    for i,(h,d) in enumerate(zip(steps,delta)):
        y=report(grad(x),d,i,steps[:i],mode)
        Q.append(norm(y))
        xn=tuple(u-h*t for u,t in zip(x,y))
        G.append(norm(grad(xn)))
        assert gap(x)-gap(xn)>=h*(1-d)*(G[-1]+G[-2])
        x=xn
        counts["edges"]+=1
    assert G[-1]<=gap(x)
    return G,Q

def trial(x,steps,delta,mode):
    n=len(steps)
    weights=[zero]*(n+1)
    weights[n]=one
    U=zero
    for i,(h,d) in enumerate(zip(steps,delta)):
        v=h*(1-d)
        U+=v
        weights[i]+=v
        weights[i+1]+=v
    Z=1+2*U
    assert sum(weights)==Z and min(weights)>=0
    G,_=path(x,steps,delta,mode)
    assert sum(w*g for w,g in zip(weights,G))<=gap(x)
    b=F(7,3)
    plateau=b*(1+U)
    assert 2*b*plateau-b*b==b*b*Z
    expected=zero
    for j in range(n+1):
        hs=steps[:j]+[zero]*(n-j)
        assert sum(hs)<=sum(steps)
        g,_=path(x,hs,delta,mode)
        assert g[-1]==G[j]
        z=plateau
        for h,d in zip(hs,delta):
            z-=h*(1-d)*min(z,b)
            assert z>=b
        expected+=weights[j]*min(z,b)**2/(Z*(2*b*plateau-b*b))
        counts["prefixes"]+=1
    assert expected==1/Z
    counts["mixtures"]+=1

def deterministic(x,n,dlt,mode):
    eps=1-dlt
    d=1+dlt
    p=eps*d
    assert 4*dlt*d<=eps**3
    G,Q=path(x,[one]*n,[dlt]*n,mode)
    t=2*d/eps
    r=t/(t+p)
    a=S=charge=zero
    for i in range(n):
        w=(a+p)/(t+p)
        assert w==1-r**(i+1)
        S+=w
        charge+=w*Q[i]*2/d
        a=t*w
        assert (1+a)*G[i+1]+charge<=gap(x)
    assert S==n-a/p
    T=gap(x)/(1+a+2*eps**2*S/d)
    j=next((j for j,q in enumerate(Q) if q<=eps**2*T),n)
    assert G[j]<=T
    counts["fallback" if j==n else "threshold"]+=1

def main():
    assert __debug__
    rng=Random(82911)
    for n in (1,2,3,4,7,11):
        for mode in range(3):
            for k in range(10):
                h=[F(rng.randrange(17),16) for _ in range(n)]
                ds=[F(rng.randrange(17),16) for _ in range(n)]
                if k==0: h=[zero]*n
                if k==1: h,ds=[one]*n,[zero]*n
                if k==2: h,ds=[one]*n,[one]*n
                x=tuple(F(rng.randrange(-100,400),13) for _ in range(3))
                trial(x,h,ds,mode)
    for n in (1,3,7,27):
        for mode in range(3):
            for x in [(F(n+1),zero,zero),(F(8),F(-2),F(80)),
                      (F(2*n+1),F(3*n+2),F(4*n+1)),(F(1,7),F(-1,2),F(1))]:
                for d in (F(1,1000),F(1,20),F(1,10),F(13968,100000)):
                    deterministic(x,n,d,mode)
    assert min(counts["fallback"],counts["threshold"])>0
    print("PASS",dict(counts))

if __name__=="__main__":
    main()

"""Finite exact checks for the posterior identities in the spread argument."""
from fractions import Fraction as F
from random import Random
from math import log2, comb
from collections import defaultdict
from decimal import Decimal, getcontext

rng = Random(783163)
def subsets(s):
    k = s
    while True:
        yield k
        if k == 0:
            return
        k = (k-1) & s

def productprob(mask, space, p):
    assert mask & ~space == 0
    return p**mask.bit_count()*(1-p)**(space.bit_count()-mask.bit_count())

def downsets(n):
    if n == 0:
        return [frozenset(),frozenset([0])]
    ds = downsets(n-1)
    return [s | frozenset(x + (1 << (n-1)) for x in t)
            for s in ds for t in ds if t <= s]

def kl(x,y):
    return sum(float(a)*log2(float(a/b)) for a,b in zip(x,y) if a)

def solve(y,b,ds):
    # A descending chain of maximum-density downsets. Hall's condition
    # and tightness on level sets below certify optimality independently.
    allx = frozenset(range(len(y)))
    f = [F(0)]*len(y)
    done = frozenset()
    while done != allx:
        best = F(-1)
        add = frozenset()
        for d in ds:
            if not done < d:
                continue
            new = d-done
            val = sum(y[x] for x in new)/sum(b[x] for x in new)
            if val > best:
                add,best = new,val
            elif val == best:
                add |= new
        for x in add:
            f[x] = best
        done |= add
    j = [a*v for a,v in zip(f,b)]
    assert sum(j) == 1
    assert all(f[z] >= f[x] for x in allx for z in subsets(x))
    # Downset inequalities are exactly the finite monotone coupling criterion.
    assert all(sum(j[x]-y[x] for x in d) >= 0 for d in ds)
    assert all(sum(j[x]-y[x] for x in allx if f[x]>=level)==0 for level in set(f))
    return f,j

def test(n,p,lam,theta):
    xs = range(2**n)
    full = 2**n-1
    ds = downsets(n)
    y = [F(rng.randint(1,100)) if rng.random() < .5 else F(0) for x in xs]
    if not sum(y):
        y[0]=F(1)
    sy=sum(y)
    y=[x/sy for x in y]
    b=[productprob(x,full,p) for x in xs]
    f,j=solve(y,b,ds)
    h=kl(j,b)
    def ratio(x,E):
        return f[x|E]/f[x] if f[x] else F(0)
    def thin(w):
        wt = {(x,s):j[x]*productprob(s,x,w) for x in xs if j[x] for s in subsets(x)}
        mass=[sum(val for (x,t),val in wt.items() if t==s) for s in xs]
        assert sum(mass)==1
        pp=p*(1-w)/(1-p*w)
        z=[sum(f[s|b]*productprob(b,full^s,pp) for b in subsets(full^s)) for s in xs]
        bb={}
        for s in xs:
            if not mass[s]:
                continue
            for E in xs:
                av=sum(val*ratio(x,E) for (x,t),val in wt.items() if t==s)/mass[s]
                assert av==z[s|E]/z[s]
                bb[s,E]=av
            for t in xs:
                if z[s|t]:
                    for i in range(n):
                        v=1<<i
                        assert bb[s,t|v] <= z[s|t|v]/z[s|t]
        return mass,bb
    m,b1=thin(lam)
    mu,bu=thin(theta)
    mk,bk=thin(F(1,2))
    t=lam/theta
    for s in xs:
        if not m[s]:
            continue
        for i in range(n):
            v=1<<i
            val=sum(mu[u]*productprob(s,u,t)*bu[u,v] for u in xs if mu[u] and (s & ~u)==0)
            assert val==m[s]*b1[s,v]
    flag=sum(mk[s] for s in xs if mk[s] for i in range(n) if bk[s,1<<i] <= F(1,8))
    assert float(flag) <= 4*h/(float(p)*(1-2**-.5)**2) + 1e-10
    q=lam*p*F(2,3) # Deliberately large to exercise suppression often.
    law={(0,0):F(1)}
    suppressed=F(0)
    for i in range(n):
        v=1<<i
        nxt=defaultdict(F)
        for (prefix,xmask),mass in law.items():
            pos=[s for s in xs if (s & (v-1))==prefix and m[s]]
            den=sum(m[s] for s in pos)
            pr=sum(m[s] for s in pos if s&v)/den
            assert pr==lam*p*sum(m[s]*b1[s,v] for s in pos)/den
            if pr>=q:
                nxt[prefix|v,xmask|v] += mass*q
                if pr>q:
                    nxt[prefix|v,xmask] += mass*(pr-q)
            else:
                suppressed += mass
                if pr:
                    nxt[prefix|v,xmask] += mass*pr
            if pr<1:
                nxt[prefix,xmask] += mass*(1-pr)
        law=nxt
    assert all(x & ~s == 0 for s,x in law)
    assert all(sum(a for (s,x),a in law.items() if s==t)==m[t] for t in xs)
    xx=[sum(a for (s,x),a in law.items() if x==t) for t in xs]
    bq=[productprob(x,full,q) for x in xs]
    assert kl(xx,bq) <= -log2(float(1-q))*float(suppressed)+1e-11
    assert sum(abs(a-v) for a,v in zip(xx,bq))/2 <= q*suppressed
    return int(bool(suppressed))

def threshold(m):
    # Decimal arithmetic independent of symbolic simplification.
    getcontext().prec=100
    D=Decimal
    lo,hi=D('0.5'),D('1')
    for _ in range(300):
        z=(lo+hi)/2
        if sum(z**i for i in range(1,m+1))<1:
            lo=z
        else:
            hi=z
    z=(lo+hi)/2
    assert abs(sum(z**i for i in range(1,m+1))-1)<D('1e-85')
    if m>1:
        for j in range(1,m+1):
            # Enumerate distinct projection cylinder types by number of zeros.
            for k in range(j+1):
                mass=z**(j-k)*(1-z)**k
                if k==0:
                    mass-=z**m
                mass/=1-z**m
                assert mass<=z**j+D('1e-85')
                if k==1:
                    assert abs(mass-z**j)<D('1e-85')
    return z

if __name__=='__main__':
    count=active=0
    for n in (1,2,3,4):
        for p in (F(1,5),F(2,5),F(1,2)):
            for lam,theta in ((F(1,7),F(1,3)),(F(1,4),F(2,5))):
                for _ in range(10):
                    active+=test(n,p,lam,theta)
                    count+=1
    print(f'{count} exact random-law checks passed. Positive suppression in {active} checks.')
    for m in range(1,31):
        z=threshold(m)
        if m<=10:
            print(f'm={m:2d}  z={z:.14f}   eta={1+log2(float(z)):.14f}')
    print('All projection-cylinder classes for m=1 through 30 checked to 85 decimal places.')

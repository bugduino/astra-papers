"""Exact finite checks of the affine projection, tilted objectives and scales."""

if not __debug__:
    raise RuntimeError("Run these checks with Python assertions enabled.")

from functools import lru_cache
from itertools import product,combinations
from random import Random
from math import factorial
from collections import Counter

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(c,a): return tuple(c*x for x in a)
def sub(a,b): return add(a,mul(-1,b))
def transpose(A): return tuple(zip(*A))
def operate(A,x): return tuple(dot(row,x) for row in A)
def compose(A,B): return tuple(tuple(dot(row,col) for col in transpose(B)) for row in A)
def one(n,i): return tuple(int(k==i) for k in range(n))
def zero(n): return (0,)*n
def submatrix(A,ids): return tuple(A[i] for i in ids)

def minor(A,i,j):
    return tuple(row[:j]+row[j+1:] for l,row in enumerate(A) if l!=i)
@lru_cache(maxsize=60000)
def det(A):
    if not A: return 1
    return sum((-1)**j*t*det(minor(A,0,j)) for j,t in enumerate(A[0]) if t)
def adj(A):
    return tuple(tuple((-1)**(i+j)*det(minor(A,j,i)) for j in range(len(A)))
                 for i in range(len(A)))
def egcd(a,b):
    if not b: return abs(a), (1 if a>=0 else -1), 0
    d,x,y=egcd(b,a%b)
    return d,y,x-(a//b)*y

def basis(vectors):
    seq=[]
    for v in vectors:
        if len(seq)==len(v): break
        D=transpose(seq+[v])
        if any(det(submatrix(D,I)) for I in combinations(range(len(v)),len(seq)+1)):
            seq.append(v)
    return tuple(seq)

stats=Counter()
@lru_cache(maxsize=30000)
def project(m,vecs):
    r=len(vecs)
    if not r:
        return (zero(m),)*m,tuple(one(m,i) for i in range(m))
    D=transpose(vecs)
    perm=next(I for I in combinations(range(m),r) if det(submatrix(D,I)))
    def expansion(I):
        mat=submatrix(D,I)
        C=compose(adj(mat),tuple(one(m,i) for i in I))
        return det(mat),C,compose(D,C)
    v,C,DC=expansion(perm)
    length=0
    if v<0: C=tuple(mul(-1,row) for row in C)
    prev=[(perm,DC)]
    g=abs(v)
    while True:
        DC=compose(D,C)
        if all(a%g==0 for row in DC for a in row):
            P=tuple(tuple(a//g for a in row) for row in DC)
            break
        i,j=next((i,j) for i in range(m) for j in range(m) if DC[i][j]%g)
        I,Y=next((i0,y) for i0,y in prev if y[i][j]%g)
        assert j in I and i not in I
        ip=tuple(i if l==j else l for l in I)
        vp,Cp,Z=expansion(ip)
        assert vp==Y[i][j]
        g1,a,b=egcd(g,vp)
        prev.append((ip,Z))
        assert g1<=g//2
        C=tuple(add(mul(a,u),mul(b,v)) for u,v in zip(C,Cp))
        g=g1
        length+=1
    stats['gcd steps '+str(length)]+=1
    assert compose(P,D)==D and compose(P,P)==P
    # Standard signed normals via adjugate on one independent row set.
    normals=[]
    v,C,_=expansion(perm)
    for i in range(m):
        if i not in perm:
            a=sub(mul(v,one(m,i)),operate(transpose(C),D[i]))
            assert not any(dot(a,u) for u in vecs)
            assert max(map(abs,a))<=factorial(m)
            normals.append(a)
    return P,tuple(normals)

def parameters(m):
    A=factorial(m)
    H=(4*A)**(A.bit_length()+5)
    R=1<<(100*(m+1)**6*A**2*(1+H)).bit_length()
    Q=R**(m+3)
    return R,Q,H

def check(F,y,drift=0,shift=None):
    m=len(y)
    R,Q,H=parameters(m)
    zz=zero(m)
    top=max(dot(y,x) for x in F)
    opt=set(x for x in F if dot(y,x)==top)
    cur=tuple(F)
    p0=cur[0]
    W=basis(sub(x,p0) for x in cur)
    P0,_=project(m,W)
    d=operate(transpose(P0),y)
    out=dot(y,p0)
    steps=0
    while max(map(abs,d)):
        steps+=1
        M=max(map(abs,d))
        assert steps<=m and len(W)>0 and opt.issubset(cur)
        assert max(abs(a) for row in P0 for a in row)<=H
        if shift is None:
            w=tuple(Q*a//M+drift for a in d)
        else:
            w=tuple((shift*Q*a-M)//(shift*M)+1 for a in d)
        assert all(abs(q*M-Q*a)<=2*M for q,a in zip(w,d))
        p=max(cur,key=lambda x:dot(w,x))
        U=()
        while True:
            P,norms=project(m,U)
            Dj=R**(len(U)+1)
            assert len(U)<len(W)
            take=False
            for a in norms:
                for sense in (1,-1):
                    alt=add(w,mul(sense*Dj,a))
                    v=max(cur,key=lambda x:dot(alt,x))
                    if dot(alt,sub(v,p))>0:
                        e=sub(v,p)
                        assert len(basis(U+(e,)))==len(U)+1
                        assert -dot(w,e)<=Dj*m*factorial(m)
                        U=U+(e,)
                        take=True
                        break
                if take: break
            if not take: break
        ww=sub(w,operate(transpose(P),w))
        nxt=tuple(x for x in cur if dot(ww,sub(x,p))==0)
        assert len(nxt)<len(cur) and opt.issubset(nxt)
        assert all(dot(ww,sub(x,p))<=0 for x in cur)
        assert set(nxt)=={x for x in cur if operate(P,sub(x,p))==sub(x,p)}
        assert all(Q*(top-dot(y,x))>=M for x in cur if x not in nxt)
        zz=add(mul(1+m*(1+m*H)*(Q+2),zz),ww)
        assert set(nxt)=={x for x in F if dot(zz,x)==max(dot(zz,u) for u in F)}
        out+=dot(d,sub(p,p0))
        assert out==dot(y,p)
        d=operate(transpose(P),d)
        assert max(map(abs,d))*R**2 <= M
        assert d==operate(transpose(P),y)
        P0,W,p0,cur=P,U,p,nxt
    assert set(cur)==opt and out==top
    stats['chain length '+str(steps)]+=1
    return steps

def main():
    m=3
    cube=tuple(product([0,1],repeat=m))
    count=0
    for mask in range(1,1<<len(cube)):
        F=tuple(x for i,x in enumerate(cube) if mask>>i&1)
        for y in product(range(-2,3),repeat=m):
            check(F,y,drift=(-1,0,1)[count%3])
            count+=1
    print('all 255 nonempty 3-bit families over 125 objectives',count,flush=True)
    rng=Random(17036)
    for m in range(2,7):
        R,Q,H=parameters(m)
        cube=tuple(product([0,1],repeat=m))
        y=tuple((3*Q)**i for i in range(m))
        assert check(cube,y)==m
        for rep in range(80):
            F=tuple(rng.sample(cube,rng.randint(1,min(11,len(cube)))))
            y=tuple(rng.choice((1,1,1,1,0))*rng.randrange(-5,6)*Q**rng.randrange(4)
                    for i in range(m))
            check(F,y,shift=1<<rng.randint(2,180))
    # Nontrivial Bezout projection. Determinants 2 and 3.
    P,_=project(4,((1,1,0,1),(0,1,1,1),(1,0,1,-1)))
    for _ in range(500):
        m=6
        vecs=basis([tuple(rng.randint(-1,1) for i in range(m)) for j in range(m-1)])
        project(m,vecs)
    print('strict multi-level objectives, random examples and projections',dict(stats))
if __name__=='__main__': main()

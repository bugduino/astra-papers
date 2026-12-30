"""Small checks for Study 022. Run with assertions enabled."""
from itertools import product,combinations
from random import Random
from fractions import Fraction as F
from collections import Counter
from math import comb,exp,log2,prod
rng=Random(22)

def allsets(n):
    return [frozenset(c) for r in range(n+1) for c in combinations(range(n),r)]

def matroids(n):
    for r in range(n+1):
        pool=[x for x in allsets(n) if len(x)==r]
        for t in range(1,1<<len(pool)):
            fam={x for i,x in enumerate(pool) if t>>i&1}
            if all(any((A-{a})|{b} in fam for b in B-A)
                   for A in fam for B in fam for a in A-B):
                yield fam

def clipped(n,B,x,T):
    order=sorted(range(n),key=lambda i:(-x[i],i))
    ranks=[max(len(A.intersection(order[:i+1])) for A in B) for i in range(n)]
    ds=[x[order[i]]-x[order[i+1]] for i in range(n-1)]
    s=x[order[-1]]
    C=ranks[-1]*s+sum(r*max(0,d-T) for r,d in zip(ranks,ds))
    xs=[sum(min(d,T,max(0,x[j]-x[order[i+1]])) for i,d in enumerate(ds))
         for j in range(n)]
    z=[(sum(x[i] for i in A),C+sum(xs[i] for i in A)) for A in B]
    H=max(u for u,v in z)
    assert H==max(v for u,v in z)==ranks[-1]*s+sum(r*d for r,d in zip(ranks,ds))
    assert all(u==v or u<v<=H-T for u,v in z)
    scale=lambda i:F(2)**(i-H)
    assert 0<=sum(scale(v)-scale(u) for u,v in z)<=len(B)*F(2)**(-T)
cnt=0
for n in range(1,6):
    for B in matroids(n):
        for j in range(4):
            x=[rng.choice([-51,-15,0,0,3,4,50,59])+10**12*(-1)**j for i in range(n)]
            clipped(n,B,x,[1,7,17,50][j])
            cnt+=1
assert cnt==1988
print("exact clipping all labelled matroids through five",cnt)

# Frobenius linear system at r=e=2, with actual c,B,q,H (not tight).
# GF4 unit a satisfies a^2=1+a. Pack coefficients in two bit planes.
def mul4(x,y):
    i,j=x&1,x>>1
    k,l=y&1,y>>1
    return ((i*k)^(j*l))+2*((i*l)^(j*k)^(j*l))
def red4(U,c):
    x,y=U
    return [(0,0),U,(y,x^y),(x^y,x)][c]
def plus4(U,V):return U[0]^V[0],U[1]^V[1]
def ker4(M):
    P={}
    dep=[]
    for j,U in enumerate(M):
        V=(1<<j,0)
        while U[0]|U[1]:
            i=(U[0]|U[1]).bit_length()-1
            c=((U[0]>>i)&1)+2*((U[1]>>i)&1)
            if i not in P:
                P[i]=red4(U,mul4(c,c)),red4(V,mul4(c,c))
                break
            U=plus4(U,red4(P[i][0],c))
            V=plus4(V,red4(P[i][1],c))
        else:
            assert V[0]|V[1]
            dep.append(V)
    return dep
def pack4(seq):
    return tuple(sum(((v>>j)&1)<<i for i,v in enumerate(seq)) for j in range(2))
def at4(W,i):
    return ((W[0]>>i)&1)+2*((W[1]>>i)&1)
def sub4(U,M):
    out=(0,0)
    for i,Y in enumerate(M):
        out=plus4(out,red4(Y,at4(U,i)))
    return out

def ag4(s):
    # l=2, n=4, c=8, B=64, q=256
    c,q=8,256
    H=1+q*(s+64)
    mask=(1<<H)-1
    def timesX(U):
        x,y=U
        return ((x<<1)^y)&mask,((y<<1)^x^y)&mask
    def timesDenom(U):
        out=[]
        for x in U:
            for i in [3,4,5,6,7,8,9,10]:
                k=1<<i
                x=(x^(x<<k)^(x<<(2*k)))&mask
            out.append(x)
        return tuple(out)
    # Right side x^2/(x+1) and y^2+y. At x=a choose y=a.
    V=[1];Y=[2]
    for i in range(1,H):
        V.append(mul4(V[-1]^int(i==2),2))
        Y.append(V[i]^(mul4(Y[i//2],Y[i//2]) if i%2==0 else 0))
    def ambient(s0):
        out=[]
        for v in [(1,0),pack4(Y)]:
            k=0 if v==(1,0) else 1
            for z in range(2*c+(s0-k)//2+1):
                out.append(v)
                v=timesX(v)
        assert len(out)==4*c+s0+1
        return out
    def raiseq(U):
        return tuple(sum(((x>>i)&1)<<(q*i) for i in range((H-1)//q+1)) for x in U)
    FM=ambient(s);GM=ambient(q*s)
    # equality after clearing D^(cq)
    eq=[raiseq(U) for U in FM]+[timesDenom(U) for U in GM]
    dep=ker4(eq)
    assert len(dep)==max(1,s)
    assert all(sub4(U,eq)==(0,0) for U in dep)
    values=[]
    for x,y in product([2,3],repeat=2):
        assert mul4(x,x)^x==1
        row=[]
        for k,w in enumerate([1,y]):
            for z in range(2*c+(s-k)//2+1):
                row.append(w);w=mul4(w,x)
        values.append(row)
    coords=[pack4(v) for v in zip(*values)]
    ev=[sub4(U,coords) for U in dep]
    assert not ker4(ev)
    # Genus one. Spaces in degrees 0,..,3 evaluate to the spans of
    # 1, then 1,x, then 1,x,(x+1)y, since the finite pole of y lies over x=1.
    known=[pack4([1]*4)]
    if s>=2:known.append(pack4([2,2,3,3]))
    if s>=3:known.append(pack4([mul4(x^1,y) for x,y in product([2,3],repeat=2)]))
    assert not ker4(known) and len(ker4(known+ev))==len(ev)
    return H,len(eq),len(ev)
print("actual tower at r=e=2, H, columns, dimension",[ag4(s) for s in range(4)])

# Small fixed evaluation space, genus zero. This also includes
# erasures from multiple elements at a single position.
def ev4(s):
    out=[]
    Y=[1]*4
    for _ in range(s+1):
        out.append(pack4(Y))
        Y=[mul4(v,i) for i,v in enumerate(Y)]
    return out
def make4(V):
    return frozenset(i*4+at4(V,i) for i in range(4))
centers=[make4(sub4(pack4(c),ev4(1))) for c in product(range(4),repeat=2)]
def decode(I):
    D=[(i,x[0]) for i in range(4) if len(x:=[v%4 for v in I if v//4==i])==1]
    if len(D)<2:return None
    s=(len(D)-2)//2
    Em,Fm=ev4(s),ev4(s+1)
    eq=[pack4([mul4(y,at4(E,i)) for i,y in D]) for E in Em]+[
        pack4([at4(G,i) for i,y in D]) for G in Fm]
    for U in ker4(eq):
        E=sub4(U,Em)
        if E==(0,0):continue
        L=len(Em)
        G=sub4((U[0]>>L,U[1]>>L),Fm)
        data=[(i,mul4(at4(G,i),mul4(at4(E,i),at4(E,i)))) for i in range(4) if at4(E,i)]
        (i,u),(j,v)=data[:2]
        slope=mul4(u^v,mul4(i^j,i^j))
        A=make4(sub4(pack4([u^mul4(i,slope),slope]),ev4(1)))
        return A if len(I&A)>=3 else None
    return None

count=0
for h in range(5):
    for I in map(frozenset,combinations(range(16),h)):
        truth=[A for A in centers if len(A&I)>=3]
        assert len(truth)<=1 and decode(I)==(truth[0] if truth else None)
        count+=1
print("all erasure and widened-center tests",count)

def sym(weights,n):
    L=[1]+[0]*n
    for w in weights:
        for i in range(n,0,-1):L[i]+=w*L[i-1]
    return L

def interval(P,n):
    from math import lcm
    Z=lcm(*(p.denominator for p in P))
    ends=[0]
    for p in P:
        assert 0<=p<=1
        ends.append(ends[-1]+int(Z*p))
    assert ends[-1]==n*Z
    pts=sorted({x%Z for x in ends}|{Z})
    marg=[0]*len(P)
    for a,b in zip(pts,pts[1:]):
        U=a+b
        I=frozenset(i for i,t in enumerate(ends[:-1]) if 2*t+(U-2*t)%(2*Z)<2*ends[i+1])
        assert len(I)==n
        for i in I:marg[i]+=b-a
        yield I
    assert [F(x,Z) for x in marg]==P

def sel(W,n,A,T,t,brute=False):
    m=len(W)
    allE=sym(W,n)
    Z=allE[-1]
    def deleted(w):
        p=1
        for k in range(1,n):p=allE[k]-w*p
        return p
    P=[F(w*deleted(w),Z) for w in W]
    hit=[C for C in A if sum(P[i] for i in C)>=T]
    seen=set()
    for I in interval(P,n):
        near=[C for C in A if len(C&I)>=T]
        assert len(near)<=1
        if n==4:assert decode(I)==next(iter(near),None)
        seen.update(near)
    assert set(hit)<=seen and len(hit)<=1
    true=Z
    cap=Z
    for C in A:
        G=sym((W[i] for i in C),n)
        H=sym((W[i] for i in range(m) if i not in C),n)
        B=[G[i]*H[n-i] for i in range(n+1)]
        assert sum(B)==Z
        assert all((i+1)*B[i-1]*B[i+1]<=i*B[i]**2 for i in range(1,n))
        true-=sum(B[t+1:])
        if hit and hit[0]==C:
            cap=sum(B[:t+1])
            k=max(range(n+1),key=B.__getitem__)
            k0=min(t,k)
            assert max(B[:t+1])==B[k0]
            for i in range(t+1):
                s=abs(i-k0)
                assert B[i]*(n+1)**comb(s,2)<=B[k0]*n**comb(s,2)
    if brute:
        ref=sum(prod(W[i] for i in I) for I in map(frozenset,combinations(range(m),n))
             if all(len(C&I)<=t for C in A))
        assert true==ref
    assert 0<true<=cap<=Z
    return bool(hit),cap-true,cap,Z
events=Counter()
for j in range(36):
    A=centers[j%len(centers)]
    W=[rng.randint(1,11)*(1 if j%2 or i not in A else 2**rng.randint(12,40)) for i in range(16)]
    chosen,_,_,_=sel(W,4,centers,3,3,True)
    events[chosen]+=1
print("exact single cap, including direct count of bases",sorted(events.items()))
for n in [12,16,24,64]:
    A=[frozenset(range(k*n,(k+1)*n)) for k in range(3)]
    for j in range(5):
        S=A[j%len(A)]
        W=[(1 if i not in S else 2**(j*50))*rng.randint(1,5) for i in range(3*n)]
        chosen,err,cap,Z=sel(W,n,A,5*n//8,3*n//4)
        if j:assert chosen
        assert err*2**(n//4)<cap
        if j==4:assert cap*2**(45*n)<Z
print("conditional tails under rare survival checked through 64 of 192")

# Two dependent parity lists. A signed kernel can have negative entries.
X=[i for i in range(64) if i.bit_count()%2==0]
Y=[i for i in range(64) if i.bit_count()%2==1]
u=F(1023,1024)
K={d:sum((1-2*((d&s).bit_count()%2))*u**s.bit_count() for s in range(64)
        if s.bit_count()<=2) for d in range(64)}
assert min(K[x^y] for x in X for y in Y)<0
tests=0
for y in Y:
    assert sum(K[x^y] for x in X)==len(X)
    for k,j in product(range(3),range(4)):
        v=(y>>(2*k))&3
        formula=prod((1+(1-2*((v^j)>>i&1))*u)/2 for i in range(2))
        value=sum(K[x^y] for x in X if (x>>(2*k))&3==j)
        assert value==len(X)*formula
        tests+=1
print("signed symbol expectations",tests)

for j,e in product(range(3,60),range(2,10)):
    r=2**(12*j)
    n=(r-1)*r**e
    L=n>>2*j
    h=8*n//r
    assert h%4==0 and 24*j<=h//4 and h<=(n>>(j+2))
    assert 24*j*(h+1)*4096<=L and L%4096==0
    assert (4096*(n+1).bit_length())**2<=L**2
    assert L//256>=13+L//1024
print("parameter checks",57*8)

# Exact block populations, 3 disjoint n-caps, very rare event with other cap at greatest risk.
for n in (16,32,64):
 tau=5*n//8
 for u,v in [(0,0),(100,0),(200,100),(500,499),(1000,998)]:
  tab=[(i,j,n-i-j,comb(n,i)*comb(n,j)*comb(n,n-i-j)<<(u*i+v*j)) for i in range(n+1) for j in range(n-i+1)]
  Z=sum(r[3] for r in tab)
  selected=[k for k in range(3) if 16*sum(r[k]*r[3] for r in tab)>=9*n*Z]
  assert len(selected)<=1
  Z1=sum(r[3] for r in tab if all(r[k]<=tau for k in selected))
  W=sum(r[3] for r in tab if max(r[:3])<=tau)
  assert 0<W<=Z1<=Z
  if u==200:
   assert Z1*(1<<(25*n))<Z and W*10000>Z1*9999
   print(n,'log2 upper bounds, retained fraction and conditional failure',Z1.bit_length()-Z.bit_length()+1,(Z1-W).bit_length()-Z1.bit_length()+1)
for t in [1, 2, 100, 2**100]:
    poly=t**4+16*t**3+36*t*t+16*t+1
    assert sum(t**sum(i<4 for i in A) for A in combinations(range(8),4)
               if 0<sum(i<4 for i in A)<4)==poly-t**4-1
for b,c in product([1,2,72,96,120],[F(5,8),F(999,1000),1-F(1,2**40)]):
    rho=1-(1-c)/(2*b)
    assert c-((1+rho*rho)/2)**b<=-(1-c)/2
print("worked example and noise bound OK")

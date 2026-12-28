"""Direct binary and split-coordinate comparisons over GF(2^20), no dependencies."""
from functools import reduce
from operator import xor
from random import Random

d,ell,K = 3,10,4
Q=1<<ell
assert (8*d*ell*K-1).bit_length()==ell
# GF(2^10), primitive generator t with t^10+t^3+1=0.
logs=[None]*Q
powers=[]
g=1
for n in range(Q-1):
    assert logs[g] is None
    logs[g]=n
    powers.append(g)
    g<<=1
    if g>=Q:
        g^=Q+9
assert g==1
powers*=2
def fmul(x,y):
    return powers[logs[x]+logs[y]] if x and y else 0
# GF(2^20) = GF(2^10)[u]/(u^2+u+c), c outside the Artin-Schreier image.
c=min(set(range(Q))-{fmul(x,x)^x for x in range(Q)})
u=Q
def mul(x,y):
    a,b=x&(Q-1),x>>ell
    e,f=y&(Q-1),y>>ell
    h=fmul(b,f)
    return (fmul(a,e)^fmul(h,c)) | ((fmul(a,f)^fmul(b,e)^h)<<ell)
def power(x,n):
    y=1
    while n:
        if n&1: y=mul(y,x)
        x=mul(x,x)
        n//=2
    return y
def inverse(x):
    assert x
    y=power(x,Q*Q-2)
    assert mul(x,y)==1
    return y
def rref(rows):
    a=[list(r) for r in rows]
    rank=0
    if not a: return []
    for j in range(len(a[0])):
        p=next((i for i in range(rank,len(a)) if a[i][j]),None)
        if p is None: continue
        a[rank],a[p]=a[p],a[rank]
        s=inverse(a[rank][j])
        a[rank]=[mul(s,x) for x in a[rank]]
        for i in range(len(a)):
            if i!=rank and a[i][j]:
                t=a[i][j]
                a[i]=[x^mul(t,y) for x,y in zip(a[i],a[rank])]
        rank+=1
        if rank==len(a): break
    return a[:rank]
def rank(rows):
    return len(rref(rows))
def dot(x,y):
    return reduce(xor,(mul(a,b) for a,b in zip(x,y)),0)
M=[[power(1<<i,1<<j) for i in range(ell)] for j in range(ell)]
M1=rref([row+[int(i==j) for j in range(ell)] for i,row in enumerate(M)])
assert len(M1)==ell and all(row[:ell]==[int(i==j) for j in range(ell)] for i,row in enumerate(M1))
inv=[row[ell:] for row in M1]
def split(v,B=M):
    return [dot(row,v[h*ell:h*ell+ell]) for row in B for h in range(len(v)//ell)]
def unsplit(w):
    return [dot(row,w[h::K]) for h in range(K) for row in inv]
def evaluate(block,x):
    val=0
    for a in reversed(block): val=mul(val,x)^a
    return val
def folded(block,a,j,number=d):
    return [evaluate(block,power(fmul(a,powers[i]),1<<j)) for i in range(number)]
def expected(w,a):
    return [y for j in range(ell) for y in folded(w[j*K:(j+1)*K],a,j)]
def rawmap(a):
    # Build the actual binary matrix by evaluating each unit input in GF(1024).
    rows=[]
    for i in range(d):
        x=fmul(a,powers[i])
        coeffs=[fmul(power(x,e),1<<j) for e in range(K) for j in range(ell)]
        rows.extend([[i for i,v in enumerate(coeffs) if (v>>b)&1] for b in range(ell)])
    return rows
def apply(rows,v):
    return [reduce(xor,(v[i] for i in inds),0) for inds in rows]
def comp(j,f):
    return [0]*(j*K)+list(f)+[0]*((ell-j-1)*K)
def killed(a,j):
    # Product over i of (X+(theta^i a)^(2^j)).
    p=[1]
    for i in range(d):
        x=power(fmul(a,powers[i]),1<<j)
        p=[v^mul(x,w) for v,w in zip([0]+p,p+[0])]
    return p
def add(x,y):
    return [a^b for a,b in zip(x,y)]
def scale(a,x):
    return [mul(a,y) for y in x]
A=comp(0,killed(3,0))
B=comp(2,killed(5,2))
C=comp(9,killed(7,9))
X=comp(0,[0,1,0,0])
X2=comp(0,[0,0,1,0])
cases={
    "three_components": [A,B,C],
    "one_component": [A,X,X2],
    "two_components": [A,X,B],
    "coupled_extension": [add(A,comp(1,scale(u,killed(3,1)))),
                           add(B,comp(5,scale(u^6,killed(5,5)))), C],
    "coupled_survival": [add(A,comp(1,[u,0,0,0])),
                          add(B,comp(3,[u^1,0,0,0])), C],
}
rng=Random(708)
for k in (36,37,39,40):
    assert (8*d*k-1).bit_length()==ell and (k+ell-1)//ell==K
    cases["random_padded_"+str(k)]=[split([rng.randrange(Q*Q) for i in range(k)]+[0]*(40-k)) for r in range(d)]
maps=[rawmap(a) for a in range(Q)]
print("GF(2^10) folded binary matrices on GF(2^20), d=3, K0=4, c =", c)
for name,rows in cases.items():
    vectors=[unsplit(w) for w in rows]
    assert [split(v) for v in vectors]==rows
    assert rank(vectors)==d
    partial={}
    for w in rref(rows):
        j=next(i for i,x in enumerate(w) if x)//K
        partial.setdefault(j,[]).append(w[j*K:(j+1)*K])
    assert sum(map(len,partial.values()))==d
    bad, flags=[],[]
    for a,mat in enumerate(maps):
        outputs=[apply(mat,v) for v in vectors]
        assert [split(y) for y in outputs]==[expected(w,a) for w in rows]
        fail=rank(outputs)<d
        flag=any(rank([folded(block,a,j,len(basis)) for block in basis])<len(basis)
                 for j,basis in partial.items())
        if fail: bad.append(a)
        if flag: flags.append(a)
        assert not fail or flag
    assert len(bad)<=len(flags)<=d*(K-1)
    assert len([a for a in bad if a<8*d*K])<=d*K
    print(name, "profile",tuple(map(len,partial.values())), "failures",bad,"flagged",flags)
print("All",len(cases)*Q,"map-space pairs and",len(cases)*Q*d,"individual split-coordinate identities passed.")

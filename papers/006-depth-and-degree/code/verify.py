"""Finite audit of the degree proof. Nonconvex support identities are checked
exactly before taking hulls. This does not certify an asymptotic theorem."""

if not __debug__:
    raise RuntimeError("Run these checks with Python assertions enabled.")

from itertools import product, combinations
from functools import lru_cache
from random import Random
from collections import Counter

rng = Random(13415)
M=5
Z=(0,)*M
U=frozenset([Z])
L=tuple(product([0,1],repeat=M))
counts=Counter()

def vecadd(a,b):
    return tuple(x+y for x,y in zip(a,b))

def mink(a,b):
    return frozenset(vecadd(x,y) for x in a for y in b)

def syndrome(x):
    return (sum(x),sum(i*u for i,u in enumerate(x)))

def expface(a,v):
    # v encodes lexicographic objectives, one signed coordinate per entry.
    key=lambda x:tuple(x[i]*s for i,s in v)
    u=key(max(a,key=key))
    return frozenset(x for x in a if key(x)==u)

def scalarface(a,f):
    u=max(map(f,a))
    return frozenset(x for x in a if f(x)==u)

def fresh():
    # Build many colliding points in a common syndrome (distance three).
    c=[]
    def addleaf(x):
        c.append(('leaf',frozenset([x]),()))
    def addgate(typ,i,j):
        a,b=c[i][1],c[j][1]
        r=a|b if typ=='+' else mink(a,b)
        c.append((typ,r,(i,j)))
    for x in L:addleaf(x)
    for i,j in combinations(range(len(L)),2):
        if syndrome(L[i])==syndrome(L[j]):
            addgate('+',i,j)
    for i in range(13):
        j=rng.randrange(32,len(c))
        k=rng.randrange(32,len(c)) if rng.random()<.75 else rng.randrange(len(c))
        if rng.random()<.55:
            # Shift k by a lattice point so both signatures agree.
            u,v=next(iter(c[j][1])),next(iter(c[k][1]))
            addleaf(tuple(x-y for x,y in zip(u,v)))
            addgate('*',k,len(c)-1)
            addgate('+',j,len(c)-1)
        elif len(c[j][1])*len(c[k][1])<=128:
            addgate('*',j,k)
        else:
            addgate('*',j,rng.randrange(32))
    return c

def check(c,signs):
    @lru_cache(None)
    def weight(a):
        if signs is None:
            return sum(max(r)-min(r) for r in zip(*a))
        return max(sum(v*s for v,s in zip(r,signs)) for r in a)-sum(min(s*t for t in r) for s,r in zip(signs,zip(*a)))
    cutoff=3 if signs is None else 1.5
    k=[a for _,a,_ in c]
    h=[weight(a) for a in k]
    # Original DAG edges (heavy choice fixed, including ties).
    edge=[[] for _ in c]
    for g,(t,a,b) in enumerate(c):
        assert len(set(map(syndrome,a)))==1
        assert h[g]>=cutoff or len(a)==1
        if t=='+':
            edge[g]=[(u,U) for u in b]
        elif t=='*':
            i,j=b
            if h[i]<h[j]:i,j=j,i
            edge[g]=[(i,k[j])]
            assert h[g]==h[i]+h[j]
        for u,w in edge[g]:
            assert h[g]>=h[u]+weight(w)
    # Exact context support for every reachable pair (including length zero).
    reach=[]
    for p in range(len(c)):
        ctx={p:U}
        for a,w in edge[p]:
            for q,v in reach[a].items():
                ctx[q]=ctx.get(q,frozenset())|mink(w,v)
        reach.append(ctx)
    net={}
    for p,ctx in enumerate(reach):
        if h[p]>=cutoff:
            alternatives=[]
            for a,r in ctx.items():
                for b,w in edge[a]:
                    if 2*h[a]>h[p]>=2*h[b]:
                        assert 2*max(h[p]-h[a],weight(w),h[b])<=h[p]
                        alternatives.append(mink(mink(r,w),k[b]))
            assert frozenset().union(*alternatives)==k[p]
            net[p]=alternatives
            counts['gates balanced']+=1
        for q,uv in ctx.items():
            assert mink(uv,k[q])<=k[p]
            assert weight(uv)<=h[p]-h[q]
            assert len(set(map(syndrome,uv)))==1
            if h[p]-h[q]<cutoff:
                assert len(uv)==1
                continue
            alternatives=[]
            for a,r in ctx.items():
                for b,w in edge[a]:
                    if q in reach[b] and 2*h[a]>h[p]+h[q]>=2*h[b]:
                        assert 2*max(h[p]-h[a],h[b]-h[q])<=h[p]-h[q]
                        assert weight(w)<=h[p]-h[q]
                        alternatives.append(mink(mink(r,w),reach[b][q]))
            assert frozenset().union(*alternatives)==uv
            net[(p,q)]=alternatives
            counts['contexts balanced']+=1
    # Deliberately keep testing all objects, including those now unused.
    t=cutoff
    seq=[]
    while t<=max(h):
        for isctx in [False,True]:
            pairs=[]
            objs=[]
            for g,alts in net.items():
                if isctx!=isinstance(g,tuple):continue
                val=h[g[0]]-h[g[1]] if isctx else h[g]
                if not (t<=val<2*t):continue
                objs.append(frozenset().union(*alts))
                candidates=[expface(a,seq) for a in alts]
                assert all(len(a)==1 for a in candidates)
                for x,y in combinations(set().union(*candidates),2):
                    diff={i for i in range(M) if x[i]!=y[i]}
                    assert len(diff)>=3
                    pairs.append(diff)
            while pairs:
                j=max(range(M),key=lambda j:sum(j in p for p in pairs))
                assert sum(j in p for p in pairs)*M>=3*len(pairs)
                pairs=[p for p in pairs if j not in p]
                seq.append((j,rng.choice([-1,1])))
                counts['restrictions']+=1
            assert all(len(expface(a,seq))==1 for a in objs)
        t*=2
    assert len(expface(k[-1],seq))==1

def projection():
    # Arbitrary nonnegative extra variables, arbitrary objective for
    # exposing a common syndrome of the translated output, tied faces.
    for _ in range(100):
        graph=frozenset(x+syndrome(x) for x in L)
        q=frozenset(tuple(rng.randrange(4) for _ in range(M+2)) for _ in range(20))
        c=rng.choice([x for x in L if len([y for y in L if syndrome(x)==syndrome(y)])>=2])
        b=syndrome(c)
        # Recode the two output coordinates in binary first. These can be
        # exposed by signed weights regardless of the integer syndrome.
        def encode(t):
            return tuple((w>>i)&1 for w in t for i in range(4))
        graph=frozenset(x[:M]+encode(x[M:]) for x in graph)
        q=frozenset(x[:M]+encode(x[M:]) for x in q)
        target=encode(b)
        criterion=lambda x:sum(u*(2*v-1) for u,v in zip(x[M:],target))
        pin=lambda a:frozenset(x[:M] for x in scalarface(a,criterion))
        f=pin(graph)
        assert f==frozenset(x for x in L if syndrome(x)==b)
        a=pin(mink(graph,q))
        assert a==mink(f,pin(q))
        obj=lambda x:syndrome(x)[0]*100+syndrome(x)[1]
        aa=scalarface(a,obj)
        bb=scalarface(pin(q),obj)
        assert aa==mink(f,bb)
        assert len(set(map(syndrome,aa)))==1
        for i in rng.sample(range(M),M):
            s=1 if sum(x[i] for x in f)*2>=len(f) else -1
            oldlen=len(f)
            f,aa,bb=[expface(u,[(i,s)]) for u in (f,aa,bb)]
            assert 2*len(f)>=oldlen
            assert aa==mink(f,bb)
            counts['face projections / directions']+=1

def parameters():
    a,L0=21,10
    d0=2**a
    ell=2*a*L0+1
    D=d0**(2*L0)
    r=D//(8*ell)
    assert 1+4*a<d0/20000
    assert 4**L0>=2*ell**2
    assert 3*ell**2<2**20
    assert r*ell**2>20*D
    assert 8*r*ell<=D
    print('Explicit choice: a =',a,'L =',L0,'ell =',ell,'D = 2^'+str(D.bit_length()-1))
    print('Support fraction exceeds or equals 1/'+str(2*ell**4))

parameters()
projection()
for _ in range(24):
    c=fresh()
    for s in [None,(1,)*M,(-1,)*M]+[tuple(rng.choice([-1,1]) for _ in range(M)) for _ in range(3)]:
        check(c,s)
        counts['circuit / weight pairs']+=1
for key,val in counts.items():print(key,val)

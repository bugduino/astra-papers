"""Finite tests for the quotient recursion. Run with python3 frobrank_composition.py."""
from collections import Counter
from itertools import combinations
from frobrank import GF, subspaces, binary_table, evaluation_table, binary_rank

def apply(rows,x):
    return sum(((x & r).bit_count() & 1)<<i for i,r in enumerate(rows))

def rowmap(rows,n):
    return [apply(rows,x) for x in range(1<<n)]

def kernel(rows,n):
    result=[]
    for x in range(1,1<<n):
        if apply(rows,x)==0 and binary_rank(result+[x])>len(result):
            result.append(x)
            if len(result)==n-len(rows):
                return result
    assert len(result)==n-len(rows)
    return result

def duality():
    counts = Counter()
    for n in range(2,6):
        byrank=[[] for _ in range(n+1)]
        for H in subspaces(n):
            if len(H)==n:
                continue
            byrank[len(H)].append((H,kernel(H,n)))
        for d in range(1,n):
            u=n-d
            for H,U in byrank[d]:
                intersects=binary_rank([*H,*U])<n
                for B,C in byrank[u]:
                    good= binary_rank(apply(B,x) for x in U)==u
                    complement=binary_rank([*B,*H])==n
                    injected=binary_rank(apply(C,x) for x in H)==d
                    assert good==complement==injected
                    counts["all H,B pairs"]+=1
                    counts["successful"]+=good
                    counts["nonzero H intersection with dual"]+=intersects
                    counts["successful with such intersection"]+=intersects and good
    print("All binary ambient spaces through five dimensions",dict(counts))


def span_mask(rows):
    vals=[0]
    for v in rows:
        vals += [x^v for x in vals]
    assert len(set(vals))==len(vals)
    return sum(1<<x for x in vals if x)

def recursion(ell):
    # Reduced example. First call uses (m,d)=(7,5), two evaluations in GF(16),
    # w=8 and u=3. Second call uses (m,d)=(8,3), one evaluation in GF(2^ell)
    # followed by all 3-row subsets. ell=4 is a negative control.
    F=GF(4)
    gamma=2
    assert F.order[gamma]==15
    inner=GF(ell)
    assert inner.order[gamma]>=8
    raw2=binary_table(inner,8,gamma,1,evaluation_table(inner,8))
    Bs=[]
    for t in raw2:
        for keep in combinations(range(ell),3):
            B=tuple(sum(((t[1<<i] >> j) & 1)<<i for i in range(8)) for j in keep)
            if binary_rank(B)<3:
                continue
            C=kernel(B,8)
            assert all(apply(B,x)==0 for x in C)
            Bs.append((B,C,span_mask(B),span_mask(C)))
    raw1=binary_table(F,7,gamma,2,evaluation_table(F,7))
    counts=Counter()
    counts['full-rank inner B, multiplicities counted']=len(Bs)
    # Every rank-three space in the eight-bit ambient domain.
    for piv in combinations(range(8),3):
        slots=[(i,j) for i,t in enumerate(piv) for j in range(t) if j not in piv]
        for mask in range(1<<len(slots)):
            U=[1<<p for p in piv]
            for k,(i,j) in enumerate(slots):
                U[i] |= ((mask>>k)&1)<<j
            Umask=span_mask(U)
            if all(Umask & kerB for _,_,_,kerB in Bs):
                if not counts['inner uncovered']:
                    print('First uncovered inner basis as bit vectors',U)
                    assert not any(binary_rank(t[x] for x in U)==3 for t in raw2)
                counts['inner uncovered']+=1
            counts['inner spaces']+=1
    counts['composed maps']=len(Bs)*len(raw1)
    minsuccess=counts['composed maps']
    minraw=len(raw1)
    for W in subspaces(7):
        if len(W)!=5: continue
        successes=0
        rawgood=0
        for t in raw1:
            H=[t[p] for p in W]
            counts['map and outer space pairs']+=len(Bs)
            if binary_rank(H)<5:
                continue
            rawgood+=1
            Hmask=span_mask(H)
            # ker(C_B) equals row(B). Success iff its mask is disjoint from H.
            successes+=sum(not (Hmask & rowB) for _,_,rowB,_ in Bs)
            for B,C,rowB,_ in (Bs[0],Bs[-1]):
                assert (binary_rank(apply(C,x) for x in H)==5) == (not (Hmask & rowB))
                counts['composed rank spot checks']+=1
        counts['outer spaces']+=1
        counts['successful pairs']+=successes
        if not successes: counts['outer uncovered']+=1
        minsuccess=min(minsuccess,successes)
        minraw=min(minraw,rawgood)
    counts['minimum successful raw seeds']=minraw
    counts['minimum successes']=minsuccess
    print("Reduced example with ell =",ell,dict(counts))
    assert counts['outer uncovered']==0
    assert counts['inner uncovered']==(3675 if ell==4 else 0)

if __name__=="__main__":
    duality()
    recursion(4)
    recursion(6)

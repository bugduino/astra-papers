"""Finite counterexample search for truncated Frobenius rows. Python 3, no imports beyond stdlib.
Usage: python3 frobrank.py
Field elements are polynomial-basis little-endian bit vectors. Binary subspaces
are enumerated by reduced echelon bases with rightmost pivots.
"""
from collections import Counter
from itertools import combinations

def subspaces(m):
    for d in range(1, m + 1):
        for piv in combinations(range(m), d):
            free = [(i,j) for i,t in enumerate(piv) for j in range(t) if j not in piv]
            for mask in range(1 << len(free)):
                w = [1 << p for p in piv]
                for k, (i,j) in enumerate(free):
                    w[i] |= ((mask >> k) & 1) << j
                yield tuple(w)

def binary_rank(columns):
    piv = {}
    for c in columns:
        while c:
            j = c.bit_length()
            if j not in piv:
                piv[j] = c
                break
            c ^= piv[j]
    return len(piv)

class GF:
    def __init__(self,l):
        self.l = l
        self.q = q = 1 << l
        irr = [0, 0b11, 0b111, 0b1011, 0b10011, 0b100101, 0b1000011][l]
        def product(x,y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                y >>= 1
                x <<= 1
                if x >= q:
                    x ^= irr
            return z
        self.mul = [[product(x,y) for y in range(q)] for x in range(q)]
        assert all(len(set(row)) == q for row in self.mul[1:])
        self.order = {}
        for x in range(1,q):
            a = x
            for i in range(1,q):
                if a == 1:
                    self.order[x] = i
                    break
                a = self.mul[a][x]
            assert x in self.order and (q-1) % self.order[x] == 0
    def pow(self,x,i):
        z = 1
        for _ in range(i):
            z = self.mul[z][x]
        return z

def evaluation_table(F,m):
    v = [[0] * (1<<m) for _ in range(F.q)]
    for x in range(F.q):
        for p in range(1,1<<m):
            v[x][p] = F.mul[x][v[x][p>>1]] ^ (p & 1)
    return v

def binary_table(F,m,g,s,t):
    # All f(alpha), f(g alpha), ... as packed columns for direct F2 rank.
    out = []
    for a in range(F.q):
        u = [0] * (1<<m)
        x = a
        for i in range(s):
            for p,z in enumerate(t[x]):
                u[p] |= z << (i*F.l)
            x = F.mul[x][g]
        out.append(u)
    return out

def det_poly(F,g,s,W):
    """Exact formal determinant by subset DP, sparse coefficient dictionaries.
    For a row index h use (j,i) = divmod(h,s) as in the draft.
    """
    D = len(W)
    dp = [{} for _ in range(1<<D)]
    dp[0][0] = 1
    for mask in range((1<<D)-1):
        j,i = divmod(mask.bit_count(),s)
        for t,p in enumerate(W):
            if (mask >> t) & 1:
                continue
            dst = dp[mask | (1<<t)]
            for k in range(p.bit_length()):
                if not ((p >> k) & 1):
                    continue
                shift = k << j
                c = F.pow(g, i*shift)
                for degree,z in dp[mask].items():
                    if z:
                        h = degree + shift
                        dst[h] = dst.get(h,0) ^ F.mul[c][z]
    out = {k:v for k,v in dp[-1].items() if v}
    expected = sum((p.bit_length()-1) << (t//s) for t,p in enumerate(W))
    assert out and max(out) == expected
    return [out.get(i,0) for i in range(expected+1)]

def valuation(F,poly,alpha):
    # Repeated synthetic division, so no derivatives in characteristic two.
    count = 0
    while True:
        work = list(poly)
        for i in range(len(work)-1,0,-1):
            work[i-1] ^= F.mul[alpha][work[i]]
        if work[0]:
            return count
        count += 1
        poly = work[1:]

def exhaustive():
    stats = Counter()
    for l in range(1,6):
        F = GF(l)
        for m in range(1,min(5,F.q-1)+1):
            spaces = list(subspaces(m))
            assert len(spaces) == [0,1,4,15,66,373][m]
            t = evaluation_table(F,m)
            for g,ordg in F.order.items():
                if ordg < m:
                    continue
                for s in sorted(set([*range(1,m+1),ordg+1])):
                    tab = binary_table(F,m,g,s,t)
                    for w in spaces:
                        ranks = [binary_rank(row[p] for p in w) for row in tab]
                        stats['binary ranks'] += F.q
                        for b in range(1,l+1):
                            D = min(len(w), b*s)
                            lack = [max(0,D-z) for z in ranks]
                            budget = s*(m-1)*((1<<b)-1)
                            assert sum(lack) <= budget,(l,m,g,s,w,b,lack,budget)
                            stats['tuples'] += 1
                            stats['positive deficit tuples'] += sum(lack)>0
                            stats['positive equality tuples'] += 0 < sum(lack) == budget
                            stats['partial last block'] += D%s != 0 and D>s
                            stats['nonprimitive gamma'] += ordg<F.q-1
                            stats['s exceeds order'] += s>ordg
                            if m > 4 or l > 4 or s > m:
                                continue
                            G = det_poly(F,g,s,w[:D])
                            assert len(G)-1 <= budget
                            total = 0
                            for a,row in enumerate(tab):
                                k = D-binary_rank(row[p] for p in w[:D])
                                v = valuation(F,G,a)
                                # Stronger bound from the least k Frobenius row weights.
                                cost = sum(1 << (i//s) for i in range(k))
                                assert v >= cost >= k >= lack[a]
                                stats['valuation checks'] += 1
                                stats['valuation > 1'] += v>1
                                stats['strictly amplified'] += cost>k
                                total += v
                            assert total <= len(G)-1
                            stats['formal determinants'] += 1
    print('Exhaustive search',dict(sorted(stats.items())))

def negative_controls():
    F=GF(2)
    tab=binary_table(F,2,2,1,evaluation_table(F,2))
    assert all(row[1] == 1 and (row[1]>>1)==0 for row in tab)
    print('Deletion: W=<1>, m=2, ell=2, s=1. Keeping second coordinate alone has rank zero for all seeds.')
    F=GF(4)
    tab=binary_table(F,5,1,5,evaluation_table(F,5))
    lack=[5-binary_rank(row[1<<i] for i in range(5)) for row in tab]
    assert sum(lack) == 26 and 5*(5-1)==20
    print('Insufficient order: ell=4, m=d=s=5, b=1, gamma=1. Sum of deficits 26 > degree budget 20.')
    F=GF(3)
    tab=binary_table(F,2,2,1,evaluation_table(F,2))
    assert tab[0][2]==0 and sum(row[2]==0 for row in tab)==1
    print('Nonuniform seed: m=2, d=s=b=1, ell=3, W=<X>, alpha=0. Deficit 1 > uniform RHS 1/8.')

def parameters():
    stats=Counter()
    for m in sorted(set(range(1,129))|{(1<<i)+delta for i in range(1,129) for delta in (-1,0,1)}):
        L=m.bit_length()
        h=128*L
        candidates={1,m,m//2}
        for e in range(0,m.bit_length()+1):
            for delta in (-1,0,1):
                candidates |= {h*(1<<e)+delta,(1<<e)+delta}
        for d in candidates:
            if not (1<=d<=m): continue
            s=(d+h-1)//h
            b=(d+s-1)//s
            ell=b+3*L
            width=s*ell
            assert b<=h and d<=s*b and (1<<ell)-1>=m
            assert m*s*(m-1)*((1<<b)-1) < (1<<ell)
            if s==1:
                stats['single block']+=1
                assert width<=131*L
            else:
                stats['many blocks']+=1
                assert 16*(width-d)<=d
    print('Integer parameter checks',dict(stats))

if __name__ == '__main__':
    negative_controls()
    parameters()
    exhaustive()

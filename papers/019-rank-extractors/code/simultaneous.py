"""Small exact checks for simultaneous.tex. Run with stock Python 3.10+."""
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, prod
from fractions import Fraction
from operator import and_

# x + alpha*y is encoded by x | y<<8, for binary bit vectors x and y.
# alpha^2 = alpha+1. All F4 experiments have ambient dimension <= 8.
S = 8
def alpha(v):
    x,y = v & 255,v >> S
    return y | ((x ^ y) << S)

def f4line(v):
    w = alpha(v)
    return (v,w,v ^ w)

def canonical(v):
    return min(f4line(v))

def span(B, ext=True):
    points = [0]
    for b in B:
        multiples = f4line(b) if ext else (b,)
        points += [v ^ m for v in points for m in multiples]
    return frozenset(points)

def rrefs(n,d,ext):
    for piv in combinations(range(n),d):
        free = [(i,j) for i in range(d) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product((0,1,1<<S,1+(1<<S)) if ext else (0,1), repeat=len(free)):
            rows = [1<<j for j in piv]
            for (i,j),v in zip(free,vals):
                rows[i] |= v << j
            yield tuple(rows)

@lru_cache(None)
def acts(M,v):
    return sum((((r & v).bit_count() & 1) << i) |
               (((r & (v>>S)).bit_count() & 1) << (S+i)) for i,r in enumerate(M))

def projective(B):
    return frozenset(canonical(v) for v in span(B) if v)

def image(M,W):
    return frozenset(canonical(acts(M,v)) for v in W)

def count_gauss(n,d,q):
    return prod(q**n-q**i for i in range(d)) // prod(q**d-q**i for i in range(d))

def width(t,q,k):
    return min(k,(t*((1<<q)-1)+1).bit_length()-1)

def joint(k,d,t,ext=True):
    """Minimise success over all tuples, using all binary kernels weighted by maps.
    Drop dominated test spaces. Repetitions cannot improve the minimum, since
    success sets are intersected. Thus the search is exhaustive modulo dominance.
    """
    r = width(t,d,k)
    M = [[span(B,False) for B in rrefs(k,k-i,False)] for i in range(r+1)]
    weights = [prod((1<<r)-(1<<j) for j in range(i)) for i in range(r+1)]
    assert sum(w*len(kers) for w,kers in zip(weights,M)) == 1<<(r*k)
    per_rank = []
    kernels = []
    for i in range(d,r+1):
        per_rank.append((((1<<len(M[i]))-1)<<len(kernels),weights[i]))
        kernels += M[i]
    masks = set()
    W_count = 0
    for B in rrefs(k,d,ext):
        W_count += 1
        W = projective(B)
        masks.add(sum(1<<index for index,K in enumerate(kernels)
                      if not any((v & 255) in K and (v >> S) in K for v in W)))
    assert W_count == count_gauss(k,d,4 if ext else 2)
    kept = [m for m in masks if not any(n != m and m & n == n for n in masks)]
    # For modest instances evaluate every combination of nondominated masks.
    assert len(kept) >= t
    def score(mask):
        return sum((mask & part).bit_count()*weight for part,weight in per_rank)
    min_ok = min(score(reduce(and_,C)) for C in combinations(kept,t))
    p = Fraction(min_ok,1<<(r*k))
    assert p >= Fraction(1,1<<(t+4))
    print(f'F{4 if ext else 2}^{k} d={d} t={t} w={r}: '
          f'{W_count} spaces, {len(kept)} minimal success masks, '
          f'{comb(len(kept),t)} intersections, minimum {p}')
    return p

@lru_cache(None)
def quot(n, rows):
    """Fixed full binary quotient, with kernel the span of the given binary rows."""
    basis = []
    D = {0}
    for v in range(1,1<<n):
        if v not in D and all(not ((v & r).bit_count() & 1) for r in rows):
            basis.append(v)
            D |= {v^w for w in D}
    assert len(span(rows,False)) == 1<<(n-len(basis))
    return tuple(basis)

def final_quotients():
    """Endgame N=4, u=5, d=q=t=2, R=1, q'=4. Earlier map drops e_3."""
    pi = (1,2,8,16)
    W = [projective(B) for B in rrefs(3,2,True)]
    E = [projective((*B,8,16)) for B in rrefs(3,2,True)]
    dual = []
    for U in E:
        # Projective nonzero annihilators of pi(U). For these images they form
        # a single projective point, or are absent. Test by direct F4 arithmetic.
        V = image(pi,U)
        def pair(x,y):
            a,b = x & 255, x >> S
            return acts((a,),y) ^ alpha(acts((b,),y))
        Y = [y for y in projective((1,2,4,8)) if all(pair(y,v)==0 for v in V)]
        assert len(Y) in (0,1)
        dual.append(Y[0] if Y else 0)
    assert sum(bool(y) for y in dual)==5
    # Group all Q by the completed binary row space. If Y_i,Y_j are distinct
    # nonzero points their images must be nonzero and projectively distinct.
    pairs = list(combinations(range(len(E)),2))
    good = set()
    deficient = unequal = count = 0
    for Q in product(range(16),repeat=2):
        B = list(Q)
        V = span(B,False)
        for e in (1,2,4,8):
            if len(V)<4 and e not in V:
                B.append(e)
                V=span(B,False)
        H = quot(4,tuple(B))
        for i,j in pairs:
            Y = {dual[i],dual[j]}-{0}
            U = image(Q,Y)
            if 0 in U or len(U)<len(Y): continue
            count += 1
            deficient += len(span(Q,False))<4
            unequal += bool(dual[i])!=bool(dual[j])
            good.add((H,i,j))
    print(f'Q stage: {count} good of {256*len(pairs)} pairs × maps, '
          f'{deficient} need row completion, {unequal} unequal deficiencies, '
          f'{len(good)} distinct (H,pair)')
    @lru_cache(None)
    def residual(H,i):
        F = frozenset(v for v in E[i] if not acts(H,acts(pi,v)))
        assert len(F)==5
        return F
    Gs = list(product(range(16),repeat=2))
    @lru_cache(None)
    def gmask(F):
        return sum(1<<ix for ix,G in enumerate(Gs) if all(acts(G,v) for v in F))
    @lru_cache(None)
    def Js(F):
        return tuple(image(quot(5,(k,)),F) for k in range(1,32))
    @lru_cache(None)
    def binary_in_sum(A,B):
        A = {0}|{x for v in A for x in f4line(v)}
        B = {0}|{x for v in B for x in f4line(v)}
        return {x^y for x in A for y in B if (x^y)<32}
    @lru_cache(None)
    def compose(out,inp):
        return tuple(sum((acts((row,),acts(inp,1<<i))<<i) for i in range(5)) for row in out)
    @lru_cache(None)
    def kill_dummy(T):
        D = tuple(acts(T,e) for e in (8,16))
        assert len(span(D,False))==4
        return compose(quot(4,D),T)
    # J ranges over a representative for every full-rank binary kernel. For each
    # surviving prefix count *all* G and verify dummy removal on a representative
    # successful G. Independently below, test dummy removal for all final kernels.
    checked = total_G = 0
    minimum = 256
    for H,i,j in sorted(good):
        F1,F2 = residual(H,i),residual(H,j)
        seen = binary_in_sum(F1,F2)
        assert len(seen)<=16
        Hp = compose(H,pi)
        for k,(A,B) in enumerate(zip(Js(F1),Js(F2)),1):
            if k in seen: continue
            assert len(A)==len(B)==5 and 0 not in A|B
            checked+=1
            mask = gmask(A)&gmask(B)
            ok = mask.bit_count()
            assert ok >= 4  # 2^8 times 2^(-2-4)
            minimum=min(minimum,ok)
            total_G+=ok
            G = Gs[(mask & -mask).bit_length()-1]
            T = Hp + compose(G,quot(5,(k,)))
            L = kill_dummy(T)
            assert all(acts(L,v) for v in W[i]|W[j])
    print(f'J stage: {checked} good kernel representatives; G stage: '
          f'{total_G} good of {checked*256}, min {minimum}/256; '
          f'checked one final dummy quotient per good J')
    n=0
    for k in range(1,32):
        T=quot(5,(k,))
        for i,U in enumerate(E):
            if k in U: continue
            assert all(acts(kill_dummy(T),v) for v in W[i])
            n+=1
    print(f'Dummy quotient: {n} successful kernel × space cases verified independently')

@lru_cache(None)
def modulus(n):
    def mod(f,g):
        while f.bit_length()>=g.bit_length():
            f ^= g<<(f.bit_length()-g.bit_length())
        return f
    for f in range((1<<n)+1,1<<(n+1),2):
        if all(mod(f,g) for k in range(1,n//2+1) for g in range((1<<k)+1,1<<(k+1),2)):
            return f
    raise AssertionError(n)

def graph_basis(d,n,c):
    """d coordinates in the domain, n in the codomain. Multiply by c in F_(2^n)."""
    out=[]
    for j in range(d):
        out.append((1<<j) | (c<<d))
        c <<= 1
        if c >> n: c ^= modulus(n)
    return tuple(out)

def cover(w,d):
    if w==d:
        yield tuple(1<<j for j in range(d))
        return
    n=w-d
    v=min(d,n)
    dummy=tuple(1<<(2*v+j) for j in range(d-v))
    for c in range(1<<n):
        yield graph_basis(v,n,c)+dummy
    if n<d:
        yield tuple(1<<(v+j) for j in range(v))+dummy
    else:
        for B in cover(n,d):
            yield tuple(b<<d for b in B)

def check_covers():
    tests=0
    for w in range(1,13):
        for d in range(1,w+1):
            union=set()
            t=0
            for B in cover(w,d):
                V=span(B,False)
                assert len(B)==d and len(V)==1<<d
                union.update(V)
                t+=1
            assert union==set(range(1<<w))
            assert t==((1<<w)+(1<<d)-3)//((1<<d)-1)
            assert width(t,d,w+1)==w
            if t>1: assert width(t-1,d,w+1)==w-1
            tests+=1
    print(f'Cover recursion: {tests} exact binary covers, 1 <= d <= w <= 12')

def adversaries():
    # The first quotient refreshes binary points in a nonbinary line.
    W=projective((1 | (2<<S),))
    assert not any(v<256 for v in W)
    assert image((1,4),W)=={1} and image((4,),W)=={0}
    assert width(5,1,4)==2
    # Carrying the +1 surplus from d=1 to q>=2 can fail in the last step.
    for q in range(2,7):
        U=[span(B,False) for B in cover(q+2,q)]
        assert len(U)==5 and set().union(*U)==set(range(1<<(q+2)))
    print('Counterexamples to shortcuts: a new binary point after projection, '
          'and t=5, surplus 1 fails for all tested auxiliary ranks q=2,...,6.')

if __name__=='__main__':
    adversaries()
    check_covers()
    for k,d,t in [(4,1,5),(4,1,6),(4,2,2),(4,2,3),(4,2,4),(4,3,2),(3,2,3)]:
        joint(k,d,t)
    final_quotients()

"""Finite checks for Study 025. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from fractions import Fraction as Q

def subsets(tab, k):
    return [sum(c) for c in combinations(tab, k)]

def groups(words, visible):
    g = defaultdict(list)
    for i, word in enumerate(words):
        g[word & visible].append(i)
    return list(map(tuple, g.values()))

def mv(m, x):
    return ((m & x).bit_count() & 1) + 2 * (((m >> 2) & x).bit_count() & 1)

def mono(F, ans):
    return all(ans[i] == ans[F[0]] for i in F)

def solve(words, f, X, name):
    s = max(words).bit_length()
    free = (1 << f) - 1
    bits = tuple(1 << i for i in range(f, s))
    ans = [tuple(mv(i, x) for x in X) for i in range(16)]
    h = [len(bits)] * 16
    for k in range(len(bits) + 1):
        for mask in subsets(bits, k):
            for F in groups(words, free | mask):
                if mono(F, ans):
                    for i in F:
                        h[i] = min(h[i], k)

    @lru_cache(None)
    def tree(F):
        # Minimum sum of all depths. Each leaf lists the observed positions.
        if mono(F, ans):
            return 0, ((F, ()),)
        options = []
        for bit in bits:
            L = tuple(i for i in F if not words[i] & bit)
            R = tuple(i for i in F if words[i] & bit)
            if L and R:
                a, A = tree(L)
                b, B = tree(R)
                options.append((a+b+len(F), tuple((U, (bit,)+path) for U,path in A+B)))
        return min(options)

    leaves = [leaf for F in groups(words, free) for leaf in tree(F)[1]]
    T = [None]*16
    for U, path in leaves:
        for i in U:
            assert T[i] is None and h[i] <= len(path)
            T[i] = len(path)
    if name == 'entries':
        assert all(t == 2*(X[0] | X[1]).bit_count() for t in h) and T == h
    if name == 'weight':
        assert max(h) <= 2
    if name == 'flag':
        assert all(h[i] <= 2 for i in range(16) if i.bit_count() == 2)

    # Pad the cheap leaves, count volumes on the entire storage cube,
    # including unused words. Check Lemma 4.1 with lambda=1/2.
    D = len(bits)
    for H in range(D+1):
        cubes = []
        for U, path in leaves:
            if len(path) > H:
                continue
            padding = [b for b in bits if b not in path][:H-len(path)]
            mask = free | sum(path) | sum(padding)
            seen = set()
            for i in U:
                a = words[i] & mask
                if a not in seen:
                    assert all((a ^ v) & (mask & k) for k,v in cubes)
                    cubes.append((mask,a))
                    seen.add(a)
        for t in range(D-H+1):
            count = 0
            for hidden in subsets(bits,t):
                for mask,a in cubes:
                    if hidden & mask:
                        continue
                    sub = [i for i in range(16) if words[i] & mask == a]
                    assert mono(sub, ans)
                    sizes = Counter(words[i] & ~hidden for i in sub)
                    count += sum(l for l in sizes.values() if l*l < 2**t)
            assert count**2 * 2**t <= (comb(D-H,t)*2**s)**2
    return sum(h),sum(T)

def contraction(words,f):
    s = max(words).bit_length()
    bits = tuple(1 << i for i in range(f,s))
    # Count agreeing ordered pairs of columns directly. At the baseline
    # cutoff only full-domain fibers remain. Also test the graph labels.
    @lru_cache(None)
    def label(F):
        return frozenset((x, mv(F[0],x)) for x in range(4)
                         if all(mv(i,x)==mv(F[0],x) for i in F))
    @lru_cache(None)
    def W(hidden):
        g = groups(words, ~hidden)
        value = Q(0)
        for F in g:
            L = label(F)
            assert len(F) <= (4//len(L))**2
            assert len(L)**2 == sum(mono(F, [tuple(mv(i,x) for x in X)
                                      for i in range(16)]) for X in product(range(4),repeat=2))
            if len(L)==4:
                value += Q(len(F)**2,2**hidden.bit_count())
        return value
    for t in range(len(bits)-1):
        for mask in subsets(bits,t):
            left = [b for b in bits if not mask&b]
            assert 16*sum(W(mask|b) for b in left) <= 15*len(left)*W(mask)
            for bit in left:
                for F in groups(words,~(mask|bit)):
                    U = tuple(i for i in F if words[i]&bit)
                    V = tuple(i for i in F if not words[i]&bit)
                    if U and V:
                        assert label(F) == label(U) & label(V)
                        if label(U)!=label(V):
                            assert 2*len(label(F)) <= max(len(label(U)),len(label(V)))

def main():
    matrices = range(16)
    cases = [('entries',list(matrices),0),
             ('permutation',[i ^ (8 if i&3==3 else 0) for i in matrices],0),
             ('flag',[2*i+int(i.bit_count()==2) for i in matrices],1),
             ('weight',[8*i+i.bit_count() for i in matrices],3),
             ('mixed',[(i*i*2+i)%32 for i in matrices],1)]
    for name,words,f in cases:
        assert len(set(words)) == 16
        contraction(words,f)
        costs = [solve(words,f,X,name) for X in product(range(4),repeat=2)]
        print(name, 'mean certificate',Q(sum(a for a,b in costs),256),
              'optimal mean decoder',Q(sum(b for a,b in costs),256))
    print("All checks passed.")
if __name__ == '__main__':
    main()

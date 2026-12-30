"""Small exact checks for Section 5. No claims about asymptotic thresholds."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial, isqrt

Q = 5
A = range(Q)
WORDS = [tuple((a*x*x+b*x+c) % Q for x in A) + (a,)
         for a, b, c in product(A, repeat=3)]
# r = 3. Omit the first two positions. Mask the next two in order.
# On the final pair, agreement on either coordinate is a conflict.


def restrict(word, coords):
    return tuple(word[i] for i in coords)


def check_masks(level, n):
    """Enumerate all ten independent mask cells, including zero-mass outcomes."""
    words = [x[2:] for x in level]
    assert len(words) == Q*n**2
    hist = defaultdict(Counter)
    maxima = Counter()
    collided = False
    for bits in range(1 << (2*Q)):
        prob_num = (n-1)**(2*Q-bits.bit_count())
        fav = Fraction(1)
        survivors = words
        for k in range(3):
            if k:
                survivors = [x for x in survivors if (bits >> (Q*(k-1)+x[k-1])) & 1]
            for b in range(1, 4-k):
                scale = n**(3-k-b)
                for coords in combinations(range(k, 4), b):
                    counts = Counter(restrict(x, coords) for x in survivors)
                    for key, d in counts.items():
                        hist[k, coords, key][d] += prob_num
                    fav = max(fav, Fraction(max(counts.values(), default=0), scale))
            if k < 2:
                rows = Counter(x[k] for x in survivors)
                cols = Counter(x[k+1:] for x in survivors)
                assert max(rows.values(), default=0) <= fav * n**(2-k)
                assert max(cols.values(), default=0) <= fav
        maxima[fav] += prob_num
        colors = []
        for x in survivors:
            forbidden = {c for a,b,c in colors if x[2] == a or x[3] == b}
            c = 0
            while c in forbidden:
                c += 1
            assert c+1 <= 2*fav
            colors.append((*x[2:], c))
        collided |= len({x[2:] for x in survivors}) < len(survivors) and prob_num > 0
    den = n**(2*Q)
    assert sum(maxima.values()) == den
    # Zero counts need no histogram entries for positive moments.
    for (k, coords, _), freq in hist.items():
        scale = n**(3-k-len(coords))
        for u in range(1, 7):
            assert sum(p*d**u for d,p in freq.items()) <= den*factorial(u)**k*scale**u
    second = sum(p*d**2 for d,p in maxima.items())/den
    sixth = sum(p*d**6 for d,p in maxima.items())/den
    assert second**3 <= sixth <= 3*(1+Q)**4*factorial(6)**2
    return collided


def gram_square(entries):
    """Columns contain Gaussian-integer pairs. Return tr((M M*)^2) exactly."""
    real, imag = Counter(), Counter()
    for col in entries.values():
        for i, (a,b) in col.items():
            for j, (c,d) in col.items():
                real[i,j] += a*c + b*d
                imag[i,j] += b*c - a*d
    return sum(x*x for x in real.values()) + sum(x*x for x in imag.values())


def fourth_roots(level, n):
    """Nonconstant weights, arbitrary word phases, all 5^5 earlier draws."""
    roots = ((1,0), (0,1), (-1,0), (0,-1), (0,0))
    data = []
    norm2 = 0
    first = defaultdict(dict)
    for x in level:
        a,b,i,j,k,l = x
        size = (1+a%2)*(1+b%2)
        phase = (a*b + i*j + k + l) % 4
        norm2 += size**2
        data.append((i,j,(k,l),size,phase))
        first[j,k,l][i] = tuple(size*v for v in roots[phase])
    assert Q*gram_square(first) == norm2**2
    total, mass = 0, 0
    for z in product(range(5), repeat=Q):
        prob_num = (4*(n-1))**z.count(4)
        mass += prob_num
        cols = defaultdict(dict)
        for i,j,key,size,phase in data:
            if z[i] == 4:
                continue
            a,b = roots[(phase-z[i]) % 4]
            c,d = cols[key].get(j,(0,0))
            cols[key][j] = c+size*a, d+size*b
        total += prob_num*gram_square(cols)
    assert mass == (4*n)**Q
    # Each nonzero draw also has a factor sqrt(n).
    assert Q*total*n**2 <= 6*mass*norm2**2


def adaptive_signs(level):
    """Both telescopes, with the second projector depending on the first draw."""
    # theta = 1/2. Keep integers until the final normalization.
    triples = list(product(A, repeat=3))
    X = {(i,j,k,l): (i*j + 2*k - l + 1) % 7 - 3
         for i in A for j,k,l in triples}
    U = {x[2:]: (-1)**sum(x) for x in level}
    energy = sum(x*x for x in X.values())
    score = sum(X[x]*u for x,u in U.items())
    # Step one rejects the coordinate i = 0.
    lost = sum(v*v for x,v in X.items() if not x[0])
    change = sum(X[x]*u for x,u in U.items() if not x[0])
    final, pairing, lost2, change2 = (Fraction(0) for _ in range(4))
    for z in product((0,-1,1), repeat=Q):
        # The second draw is averaged exactly by E[zz*] = Id.
        v = (0,) + z[1:]
        denom = sum(x*x for x in v) or 1
        factor = Fraction(2*2**z.count(0), 4**Q)
        for k,l in product(A, repeat=2):
            m = [sum(z[i]*U.get((i,j,k,l),0) for i in A) for j in A]
            y = [sum(v[i]*X[i,j,k,l] for i in A) for j in A]
            dot = sum(v[j]*y[j] for j in A)
            # P2 = Id - v v*/denom annihilates the contracted equality factor.
            py = [denom*y[j]-dot*v[j] for j in A]
            assert sum(v[j]*py[j] for j in A) == 0
            final += factor*sum(x*x for x in py)/denom**2
            pairing += factor*sum(m[j]*py[j] for j in A)/denom
            lost2 += factor*dot**2/denom
            change2 += factor*dot*sum(m[j]*v[j] for j in A)/denom
    assert score-pairing == change+change2
    assert energy-final == lost+lost2 and 0 < final < energy
    assert change2 and lost2


def main():
    for coords in combinations(range(6), 3):
        assert len({restrict(x, coords) for x in WORDS}) == Q**3
    collision = False
    for u,v in [(1,1), (1,4), (2,2), (3,3), (5,5)]:
        n = isqrt(u*v)
        assert n*n == u*v
        level = [x for x in WORDS if x[0] < u and x[1] < v]
        collision |= check_masks(level, n)
        fourth_roots(level, n)
        if (u,v) == (2,2):
            adaptive_signs(level)
    assert collision
    print("Five support profiles, 5120 mask cases, moments 1 to 6 and all survivor colors.")
    print("15625 fourth-root cases and 243 first-row histories for both adaptive telescopes.")


if __name__ == '__main__':
    main()

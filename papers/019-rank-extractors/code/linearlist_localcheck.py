"""Finite-chart checks for Lemma local. Python 3, no dependencies."""
from collections import Counter
from itertools import product
from fractions import Fraction

# Coordinates (low bit) + (high bit) u, where u^2 = u+1 in GF(4).
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
points = list(product(range(4), repeat=4))
full = (1 << len(points)) - 1
binary = sum(1 << i for i,p in enumerate(points) if max(p) <= 1)

def row_image(r, p):
    a,b,c,d = p
    return ((r&1) ^ (a if r&4 else 0) ^ (c if r&8 else 0),
            ((r>>1)&1) ^ (b if r&4 else 0) ^ (d if r&8 else 0))

def determinant(r, s, p):
    a,b = row_image(r,p)
    c,d = row_image(s,p)
    return mul[a][d]^mul[b][c]

cuts, representative = Counter(), {}
for r,s in product(range(16), repeat=2):
    mask = sum(1<<i for i,p in enumerate(points) if not determinant(r,s,p))
    cuts[mask] += 1
    representative[mask] = (r,s)
successes = [sum(count for mask,count in cuts.items() if not (mask>>i)&1)
             for i in range(len(points))]
assert min(successes) >= 64
print("GF(4), k=4 d=2, chart [I;X]. All 256 binary matrices, 256 points.")
print("Distinct cuts", len(cuts), "successful matrices per point", sorted(Counter(successes).items()))

# Enumerate all intersections of zero sets, retaining a shortest witness.
history = {full: ()}
intersections = [full]
for z in intersections:
    for m in cuts:
        w = z&m
        if w not in history:
            history[w] = history[z]+(representative[m],)
            intersections.append(w)
print("Distinct intersections", len(intersections))
extra = [z for z in intersections if z and not (z&binary)]
if extra:
    z=extra[0]
    print("Caution: common zeros over GF(4) but none on the binary affine chart.")
    print("Binary row masks", history[z], "points", [p for i,p in enumerate(points) if (z>>i)&1])

# GF(4) polynomials as functions on this finite chart reduce modulo x^4=x
# without degree increase. Thus exponents 0..3 suffice, and H(12)=|Z|.
monomials = []
for e in product(range(4), repeat=4):
    lo=hi=0
    for i,p in enumerate(points):
        v=1
        for x,t in zip(p,e):
            for _ in range(t):
                v=mul[x][v]
        lo |= (v&1)<<i
        hi |= (v>>1)<<i
    monomials.append((sum(e),lo,hi))
monomials.sort()

def hilbert(z):
    h = [0]*13
    reducers = {}
    for deg,a,b in monomials:
        a &= z
        b &= z
        while a|b:
            i = (a|b).bit_length()-1
            v = ((a>>i)&1) + 2*((b>>i)&1)
            if i in reducers:
                aa,bb = reducers[i][v]
                a ^= aa
                b ^= bb
            else:
                if v==2: a,b = a^b,a
                if v==3: a,b = b,a^b
                reducers[i] = (None,(a,b),(b,a^b),(a^b,a))
                h[deg] += 1
                break
        if len(reducers)==z.bit_count(): break
    for i in range(1,len(h)): h[i]+=h[i-1]
    assert h[-1]==z.bit_count()
    return h+[h[-1]]*2

tables = {z:hilbert(z) for z in intersections}
worst = Fraction(0)
checks = 0
for z,h in tables.items():
    expected = [sum(n*tables[z&m][i] for m,n in cuts.items()) for i in range(15)]
    for i,v in enumerate(expected):
        assert v <= 256*h[i]-64*(h[i-2] if i>=2 else 0)
        checks += 1
    def potential(row):
        return sum(3**t*4**(12-t)*row[t] for t in range(12))+4*3**12*row[12]
    if z:
        ratio = Fraction(potential(expected),256*potential(h))
        assert ratio <= Fraction(7,8)
        worst = max(worst,ratio)
print("Hilbert inequalities", checks, "max exact weighted ratio", str(worst))
assert 2*15**16 < 16**16
print("15/16 < 2^(-1/16) confirmed by integer arithmetic.")

# Check the same four masks on all binary spaces, including other charts.
matrices = ((5,4),(10,8),(15,12),(13,11))
planes = sorted({tuple(sorted((x,y,x^y))) for x in range(1,16) for y in range(x+1,16)})
def rank2(r,s,x,y):
    dot = lambda v,w: (v&w).bit_count() & 1
    return (dot(r,x)&dot(s,y)) ^ (dot(s,x)&dot(r,y))
good = [sum(rank2(r,s,x,y) for r,s in matrices) for x,y,_ in planes]
assert len(planes)==35 and min(good)==1
for alpha in [2,3]:
    assert all(not determinant(r,s,(alpha,0,0,alpha)) for r,s in matrices)
print("Same 4 matrices, all 35 GF(2) planes. Success histogram",sorted(Counter(good).items()))
print("None succeeds on either conjugate GF(4) plane with X=alpha I.")

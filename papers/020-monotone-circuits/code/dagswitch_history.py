"""Finite check of reverse support logic only, independent of asymptotic spread estimates."""
from fractions import Fraction
from itertools import product

pairs = tuple(product(range(2),repeat=2))
bits = lambda length: product(range(2), repeat=length)
U = frozenset(("a", "a'", "b", "c", "c0", "d", "f"))
# f denotes a block of 5 bits. The initial word on this block is 00000.
D = U | {"e", "g"}
T = {"a", "e"}
S = [U & T, {"b"}, {"c"}]
W = [None, {"c0","d"}, {"a","d"}, {"b","d"}]
V = [None, {"a","a'","b","c","d"}, {"a'","b","c","d"}, {"a'","c"}]
Us = [U, V[1], V[2]]
X = [None, {"a","b","c0","d"}, {"a","b","c","d"}, {"a'","b","c","d"}]
F = [None] + [X[i] - W[i] for i in range(1,4)]
P = {"c0","d"}
E = (F[1] - S[0]) | P
assert E == {"b","c0","d"}
for i in range(1,4):
    assert not (W[i] & S[i-1])
    assert (W[i] | V[i]) <= Us[i-1]
    assert F[i] <= V[i]
    if i > 1:
        assert F[i-1] <= X[i]
        assert F[i-1] & S[i-1] <= F[i]

Y = [dict(zip(("a","a'","b","c","d"),t),c0=0,f=0) for t in bits(5)]
Y1 = lambda B: [y for y in Y if y["b"]==B]
Y2 = lambda C: [y for y in Y if y["a"]!=y["a'"] and y["c"]==C]
Y3 = Y2(0) + Y2(1)
def shatters(words,cells):
    return len({tuple(y[z] for z in sorted(cells)) for y in words}) == 2**len(cells)
for j in range(2):
    assert shatters(Y1(j),(W[2]|V[2])-S[1])
    assert shatters(Y2(j),(W[3]|V[3])-S[2])
assert shatters(Y3,F[3])
# Available law is uniform except that block f must be nonzero.
# Parent words all have block f zero. e is outside U and fixed to the value at a.
def available(beta):
    for t in bits(6):
        for f in range(1,32):
            yield dict(zip(("a'","b","c","c0","d","g"),t),a=beta,e=beta,f=f)
L = {j:list(available(j)) for j in range(2)}
assert all(shatters(L[j],(W[1]|V[1])-S[0]) for j in range(2))
# Exact toy mask-post check. Conditioning costs precisely 2^|E'| on each subset E'
# in the first test. The empty labeled mask fits the factor-two cap at r=1/32.
assert Fraction(31,32)**(len(D)+4) >= Fraction(1,2)
assert (32**20 <= 2*31**20) # 32/31 <= 2^(1/20), sufficient for (1/20,0)
changes2 = changes1 = good = 0
for A,C,B,Dbit in bits(4):
    # Ask A,C at F3. The supporting history starts with b=0, beta=1-A.
    y3 = next(y for y in Y3 if y["a'"]==A and y["c"]==C and y["b"]==0)
    # Ask B and re-use C. Stay in the same Y2 state. Y1 history can change.
    y2 = next(y for y in Y2(C) if y["b"]==B and y["a'"]==A)
    changes2 += y3["b"]!=y2["b"]
    # Re-use both A,B on F1, now using a instead of a'. Switch base beta.
    y1 = next(y for y in Y1(B) if y["a"]==A)
    changes1 += y2["a"]!=y1["a"]
    beta = y1["a"]
    # Re-use C at c0, ask Dbit. c0 was always zero during planning.
    post = [z for z in L[beta] if (z["b"],z["c0"],z["d"])==(B,C,Dbit)]
    assert len(post)*8==len(L[beta])
    assert all((z["a"],z["b"],z["c0"],z["d"])==(A,B,C,Dbit) and z["f"]!=0 for z in post)
    good += 1
print(f"{good}/16 reply paths passed, {changes2} first-level state changes and {changes1} base-part changes.")

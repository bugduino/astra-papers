"""Enumerate the two-row example from the signed grid construction.

Run with Python 3. The first test uses no shifts or sign changes. The other
31 use a fixed random seed. Each case exhausts all 512 check assignments.
This illustrates the term counts in the Lean theorem.
"""

from itertools import product
from random import Random
from collections import Counter
seed = Random(6472)
def square(size):
    return list(product(range(size), repeat=2))
T=square(2)
V=square(3)
def move(t,i):
    return tuple(a+int(i==j) for j,a in enumerate(t))
internal={(move(t,i),i):t for i in range(2) for t in T}
external=[(v,i) for v in V for i in range(2) if (v,i) not in internal]
assert len(external)==10 and {v for v in V if all((v,i) in external for i in range(2))}=={(0,0),(2,2)}
for rep in range(32):
    def bit(): return seed.randrange(2) if rep else 0
    a = {(t,i):bit() for t in T for i in range(2)}
    b = {(v,i):bit() for v in V for i in range(2)}
    signs = {(t,i,x):(-1)**bit() for t in T for i in range(2) for x in range(2)}
    entries=Counter()
    for vals in product(range(2),repeat=len(V)):
        y=dict(zip(V,vals))
        w={(t,i):y[move(t,i)]^b[move(t,i),i] for t in T for i in range(2)}
        if not all(w[t,0]^a[t,0]==w[t,1]^a[t,1] for t in T):
            continue
        out=tuple(y[v]^b[v,i] for v,i in external)
        value=1
        for t,i in w:
            value*=signs[t,i,w[t,i]]
        entries[out]+=value
    assert len(entries)==32 and sum(v**2 for v in entries.values())==32
    for j in range(2):
        assert len({tuple(x for x,(_,i) in zip(z,external) if i==j) for z in entries})==32
print('Example passed for both orders with identity and 31 further signed, translated wirings.')

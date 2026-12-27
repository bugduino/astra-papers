"""Two exact tests. Standard Python 3.9 or later."""
from functools import cache
from fractions import Fraction
from itertools import product
from math import prod

# Limiting graph for two three-bit repetition blocks. A shared maximum is
# used in a product and then cancelled by division. Encode binary row sets
# and column vectors as nonnegative integer masks.
def graph_check():
    zero = 0
    rows = []
    tied, linear = [], []
    def rule(y, x):
        linear.append(len(rows))
        rows.append((y, x))
    def choice(y, x):
        tied.append(len(rows))
        rows.extend([(y, zero), (y ^ x, zero)])
    for shift, offset in ((0,0), (3,3)):
        u,v,w = (1 << (shift+i) for i in range(3))
        rule(u, 3 << offset)
        rule(u ^ v, 4 << offset)
        choice(w, v)
    # g = a + b, h = g + a, output = h - a in log coordinates
    rule(64 ^ 4 ^ 32, 0)
    rule(128 ^ 64 ^ 4, 0)
    rule(256 ^ 128 ^ 4, 0)
    allrows = (1 << len(rows))-1
    deps = {}
    for mask in range(allrows+1):
        a = x = 0
        for i,(y,v) in enumerate(rows):
            if mask >> i & 1:
                a ^= y
                x ^= v
        if not a:
            deps[mask] = x
    @cache
    def image(J):
        return {x for mask,x in deps.items() if not (mask & ~J)}
    assert image(allrows)=={0,7,56,63}
    def rank(space):
        assert len(space) & (len(space)-1)==0
        return len(space).bit_length()-1
    for marks in (linear, [i+1 for i in tied]):
        assert image(allrows ^ sum(1<<j for j in marks))=={0}
    def dim(J):
        return rank([mask for mask in deps if not mask & ~J])
    @cache
    def live(history):
        J = allrows
        for i in history:
            J &= ~(1 << (tied[i//3]+1))
        return J
    # Charge the exact local cut and use a fixed balanced tree on rows.
    def potential(J, active):
        r = rank(image(J & active))
        if not r:
            return 0
        ids = [i for i in range(len(rows)) if J>>i & 1]
        if len(ids)==1:
            return 2**r
        B = sum(1<<i for i in ids[:len(ids)//2])
        D = J ^ B
        charge = dim(J)-dim(B)-dim(D)
        assert r <= charge+rank(image(B&active))+rank(image(D&active))
        children = potential(B,active)+potential(D,active)
        return 2**charge*children if children else 2**r
    count=0
    for length in range(4):
        for history in product(range(6),repeat=length):
            count+=1
            J = live(history)
            expected = {x for x in (0,7,56,63) if all(not x>>i & 1 for i in history)}
            assert image(J)==expected
            for mask in range(allrows+1):
                n=rank(image(mask & J))
                drops=sum(rank(image(mask & live(history+(i,))))<n for i in range(6))
                assert not n or drops>=3
            q=potential(allrows,J)
            if q:
                future = sum(max(1,potential(allrows,live(history+(i,)))) for i in range(6))
                assert Fraction(future,6)<=Fraction(3,4)*q
    print(f'{count} histories, {len(deps)} dependencies, {allrows+1} subsets per history passed')

def median_check():
    # Evaluate independent positive weights for assignment, sign and big-endian
    # address bits. Compare the recurrence with summing all actual words.
    tested = 0
    for n in range(1,5):
        for k in range(3):
            labels = tuple(range(3*k))
            inds = tuple(range(1,n+1))
            @cache
            def occ(a,j,s):
                bits = format(j, '0'+str(n.bit_length())+'b')
                return (2+a)**s * prod(2+(a+u)%5 for u,b in enumerate(bits) if b=='1')
            # Direct sum over assignments, factoring independent clauses.
            total = 0
            for assignment in product((0,1),repeat=n):
                weight = prod((i+2)**bit for i,bit in zip(inds,assignment))
                for clause in range(k):
                    both, false = 1,1
                    for a in range(3*clause,3*clause+3):
                        both *= sum(occ(a,j,s) for j in inds for s in (0,1))
                        false *= sum(occ(a,j,assignment[j-1]) for j in inds)
                    weight *= both-false
                total += weight
            @cache
            def partitions(S):
                valid = []
                for part in product(range(3), repeat=len(S)):
                    L,B,R=(tuple(a for a,r in zip(S,part) if r==v) for v in range(3))
                    if len(L)<(len(S)+1)//2<=len(L)+len(B):
                        valid.append((L,B,R))
                return valid
            # Reuse numerical test results only within one truth assignment.
            # The paper charges the fully expanded expression.
            @cache
            def formula(I,S):
                if not S:
                    return prod(i+3 for i in I)
                value = 0
                for j in I:
                    for L,B,R in partitions(S):
                        if (L and j==I[0]) or (R and j==I[-1]):
                            continue
                        f = formula(tuple(i for i in I if i<j),L)
                        g = formula(tuple(i for i in I if i>j),R)
                        for t in (0,1):
                            value += f*g*(j+2)**t*prod(occ(a,j,t^truth[a]) for a in B)
                return value
            result = 0
            for truth in product((0,1),repeat=len(labels)):
                if all(any(truth[i:i+3]) for i in range(0,len(labels),3)):
                    formula.cache_clear()
                    result += formula(inds,labels)
            assert result==total
            tested+=1
    print(f'{tested} exact weighted clause sums passed')

if __name__ == '__main__':
    graph_check()
    median_check()

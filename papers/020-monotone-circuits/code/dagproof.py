"""Finite checks for the ordered two-tags and triangle argument.
These are regression checks, not tests of the asymptotic conclusion.
Run from the workspace with python3 dagproof.py.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random


def subsets(bits):
    s = bits
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & bits


def add_law(target, source, scalar=Q(1)):
    for key, value in source.items():
        target[key] += scalar * value


def bernoulli(n, p):
    for mask in range(1 << n):
        s = mask.bit_count()
        yield mask, p**s * (1-p)**(n-s)


def check_triangle_median():
    # The complement is itself a (reversed-order) triangle, so the
    # worst-case partner of every first triangle can be taken exactly.
    checked = 0
    for rows in product(range(8), repeat=3):
        if any((u & v) not in (u,v) for u in rows for v in rows):
            continue
        for row_weights in product([1, 3], repeat=3):
            sortedrows = sorted(range(3), key=lambda i:-rows[i].bit_count())
            run = 0
            for i in sortedrows:
                run += row_weights[i]
                if 2*run >= sum(row_weights):
                    pivot = rows[i]
                    break
            for col_weights in product([1, 2, 4], repeat=3):
                def weight(mask):
                    return sum(v for i,v in enumerate(col_weights) if (mask>>i)&1)
                first = 2*weight(pivot) >= sum(col_weights)
                x = [i for i in range(3) if (rows[i] & pivot) == (pivot if first else rows[i])]
                y = pivot if first else (7 ^ pivot)
                assert 2*sum(row_weights[i] for i in x) >= sum(row_weights)
                assert 2*weight(y) >= sum(col_weights)
                assert all((rows[i] & y) == (y if first else 0) for i in x)
                checked += 1
    return checked


def ordered_step(n, old, score, lam, bound, L):
    # Pair weights are subprobabilities. The input state records
    # (first row, current fragment, second row) for a fixed history.
    eps = Q(1, 2**L)
    cached = {}
    loss_quantile = Q(0)
    loss_large = Q(0)
    reference_loss = Q(0)
    second_in = defaultdict(Q)
    second_out = defaultdict(Q)
    for (x,D,t),w in old.items():
        second_in[t] += w
    outputs = []
    for Z, pz in bernoulli(n,lam):
        nxt = defaultdict(Q)
        for (x,D,t),w in old.items():
            U = D | Z
            if U not in cached:
                kernel = defaultdict(Q)
                for (_,D2,t2),v in old.items():
                    if (D2 & ~U) == 0:
                        kernel[D2,t2] += v/lam**D2.bit_count()
                cached[U] = kernel
            kernel = cached[U]
            total = sum(kernel.values())
            eligible = {pair:v for pair,v in kernel.items() if score[pair[1]] <= score[t]}
            low = sum(eligible.values())
            reference_loss += pz * w * sum(v for (D2,t2),v in kernel.items() if 2*(D&D2).bit_count() > bound) / total
            if low < eps*total:
                loss_quantile += pz*w
                continue
            for (D2,t2),v in eligible.items():
                new_weight = w*v/low
                intersection = D&D2
                assert score[t2] <= score[t] <= score[x]
                if 2*intersection.bit_count() > bound:
                    loss_large += pz*new_weight
                else:
                    nxt[x,intersection,t2] += new_weight
                    second_out[t2] += pz*new_weight
        outputs.append((Z,pz,nxt))
    assert loss_quantile <= eps * sum(old.values())
    assert loss_large <= reference_loss/eps
    assert all(v <= second_in[t]/eps for t,v in second_out.items())
    return outputs, loss_quantile, loss_large


def ordered_multiround():
    # Artificial small rates exercise the algebra of the transition.
    # These instances are much too small for the asymptotic spread lemma.
    rng = Random(672659)
    n = 4
    L = 1
    nonzero_quantile_losses = 0
    nonzero_intersection_losses = 0
    checked = 0
    for z in range(24):
        # Allow ties and varying sizes to test the empty-fragment cases.
        rows = rng.sample(range(1,1<<n),rng.randrange(4,8))
        weights = [rng.randrange(1,12) for _ in rows]
        pi = {row:Q(w,sum(weights)) for row,w in zip(rows,weights)}
        score = {row:rng.randrange(4) for row in rows}
        p = Q(1+(z%3),5)
        initial = {(x,x,x):w for x,w in pi.items()}
        state = [(0,Q(1),initial)]
        for bound in [4,2]:
            nxt = []
            for prev,prob,law in state:
                outcomes,lq,li = ordered_step(n,law,score,p,bound,L)
                nonzero_quantile_losses += (lq>0)
                nonzero_intersection_losses += (li>0)
                for sample,prob2,law2 in outcomes:
                    union = prev|sample
                    assert all((D&~x)==0 and (t&~(union|D))==0 for x,D,t in law2)
                    nxt.append((union,prob*prob2,law2))
            state = nxt
        union_mass = defaultdict(Q)
        flat = defaultdict(lambda: defaultdict(Q))
        second = defaultdict(Q)
        for W,prob,law in state:
            union_mass[W] += prob
            for (x,D,t),w in law.items():
                F = t & ~W
                assert F.bit_count() <= L and (F&~x)==0
                assert score[t] <= score[x]
                flat[W][x,F,t] += prob*w
                second[t] += prob*w
        assert all(w <= 2**(2*L)*pi[t] for t,w in second.items())
        for W,prob in bernoulli(n,1-(1-p)**2):
            assert union_mass[W] == prob
            first = defaultdict(Q)
            triples = {tr:v/prob for tr,v in flat[W].items()}
            cumulative = defaultdict(Q)
            for (x,F,t),v in triples.items():
                first[x] += v
                for y in rows:
                    if score[y] >= score[t]:
                        cumulative[F,y] += v
            assert all(v <= pi[x] for x,v in first.items())
            for tau in [Q(1,4),Q(1,4**4)]:
                discarded = defaultdict(Q)
                accepted = set()
                for (x,F,t),v in triples.items():
                    if cumulative[F,t] < tau:
                        discarded[F] += v
                    else:
                        accepted.add(x)
                        assert cumulative[F,x] >= tau
                assert all(w < tau for w in discarded.values())
                assert sum(pi[x] for x in rows if x not in accepted) <= 1-sum(triples.values())+sum(discarded.values())
                checked += 1
    assert nonzero_quantile_losses and nonzero_intersection_losses
    return checked, nonzero_quantile_losses, nonzero_intersection_losses


def naive_retention_counterexample():
    # L >= N, so there is no grouping round, and W covers every row.
    N = 2
    L = N
    tau = Q(1,N**(4*L))
    weights = [tau/2,1-tau/2]
    # Both rows have F=empty, ordered by score 0,1. The first is too light.
    assert sum(weights) >= tau and weights[0] < tau
    return str(weights[0]),str(tau)


def check_switch_example():
    # U = {a,b_1,...,b_k}, D = U + {d,e}, T_beta = {a,d}.
    # Under the old word law b has even parity, under lambda_beta odd.
    # The two laws have disjoint support on U, even when beta is fixed.
    k = 11
    words = [y for y in range(1<<k) if y.bit_count()%2]
    old = [y for y in range(1<<k) if not y.bit_count()%2]
    assert not (set(words)&set(old))
    max_alpha = 0
    patterns = 0
    for mask in range(1<<k):
        counts = defaultdict(int)
        for y in words:
            counts[y&mask] += 1
        j = mask.bit_count()
        assert len(counts) == 1 << min(j,k-1)
        # Raising the projection cap to k removes fractional exponents.
        assert max(counts.values())**k * 2**((k-1)*j) <= len(words)**k
        max_alpha = max(max_alpha, max(counts.values())/len(words))
        patterns += len(counts)
        if j<k:
            # Every word is feasible, and the remaining coordinates are
            # uniform on a parity class. A randomly labeled product mask
            # at rate r=1/4 is consistent unless it fixes all residual
            # coordinates to a pattern of the wrong parity.
            assert len(counts) == 1<<j
            r = Q(1,4)
            assert 1-r**(k-j)/2 >= Q(1,2)
    return k,patterns


def check_weakmatch_parameters():
    # An explicit conservative sufficient choice of the slack exponent.
    tests = 0
    for d in [1,2,7,101,10309]:
        for omega in [Q(1,10**9),Q(1,3),Q(1),Q(20),Q(10**9)]:
            u = int(16*(d+2)/omega)+3
            k = 2*u+1
            dp = Q(2*u-1,2)
            kap = Q(1,8)
            sig = Q(1,8*u)
            b = omega/(2*k)
            delta = min(b,1)/(1000*u*u)
            assert (dp+kap)/(1-sig)<u
            assert b > 4*delta
            assert kap*(b-2*delta) > 2*delta
            assert min(sig*(b-2*delta),d+1) > (2*(u-1)+4)*delta
            assert (u-dp-kap)*(b-2*delta) > (2*u+4)*delta
            A = 2*u*u+6*u+1
            assert k*A*delta < omega/2
            assert omega*dp/4 > d+1
            tests += 1
    return tests


if __name__ == '__main__':
    print('Weighted triangle median cases',check_triangle_median())
    print('Ordered posterior checks, nonzero quantile losses, nonzero intersection losses',ordered_multiround())
    print('Naive retention counterexample masses (ordered, threshold)',naive_retention_counterexample())
    print('Switch example parity length and nonempty pattern count',check_switch_example())
    print('Explicit weak matching exponent cases',check_weakmatch_parameters())

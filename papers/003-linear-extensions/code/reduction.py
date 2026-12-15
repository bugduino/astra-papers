"""Construct the two-level orders in the paper. Python 3.10+.

Variables are numbered from 1. Negative integers denote negated literals.
An input list of lists requires exactly one true literal per list.
The output stores upper vertices as integers from 0, and each lower vertex
as a tuple of upper neighbors. Repeated tuples are distinct vertices.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product


def conjunction(a, b, z, first):
    """Lists encoding z = a AND b. Reserve four fresh IDs starting at first."""
    t00, t01, t10, t11 = range(first, first + 4)
    return [(t00, t01, t10, t11), (-a, t10, t11),
            (-b, t01, t11), (-z, t11)]


def normalize(lists, sign):
    """Split four-entry lists. Make a separate copy at each occurrence."""
    if not lists or not all(1 <= len(row) <= 4 for row in lists):
        raise ValueError("use nonempty lists of length at most four")
    ids = {abs(t) for row in lists for t in row}
    if 0 in ids or sign <= 0 or sign not in ids:
        raise ValueError("use positive variable IDs and include the sign bit")
    fresh = max(ids) + 1
    short = []
    for row in lists:
        if len(row) == 4:
            a, b, c, d = row
            short.extend([(a, b, fresh), (-fresh, c, d)])
            fresh += 1
        else:
            short.append(row)
    result, chains, last = [], [], {}
    number = 0
    for row in short:
        new = []
        for t in row:
            v = abs(t)
            number += 1
            if v in last:
                chains.append((last[v], -number))
            last[v] = number
            new.append(number if t > 0 else -number)
        result.append(tuple(new))
    return result + chains, last[sign]


def clauses(row):
    """An at-least-one clause and the pairwise exclusions."""
    return [tuple(row)] + [(-x, -y) for x, y in combinations(row, 2)]


def triple(left, right, third, parity, cap=None):
    """The four lower vertices in one H factor."""
    extra = () if cap is None else (cap,)
    return [(left[i], right[j], third[i ^ j ^ parity]) + extra
            for i, j in product(range(2), repeat=2)]


def literal(aux, pair, positive, r, q):
    """Six lower vertices for one literal, with min(r,q) flattened."""
    a, b = aux
    t, u = (pair[1], pair[0]) if positive else pair
    return [(b, q), (b, t, r, q), (a, r, q),
            (a, t, q), (a, u, r, q), (b, u, r, q)]


@dataclass
class Construction:
    n_upper: int
    path: list
    variables: dict
    clauses: list
    cuts: list
    links: list

    @property
    def endpoints(self):
        return self.path[-1]

    def lower(self, leaf=None):
        """Q for leaf=None, Q_0 for 0, Q_1 for 1."""
        rows = [(self.path[0][1],)]
        for link in self.links:
            rows.extend(link)
        for _, factors in self.clauses:
            rows.extend(factors)
        if leaf is not None:
            rows.append((self.endpoints[leaf],))
        return rows


def build(lists, sign):
    """Take normalized lists and a designated positive variable ID."""
    occurrences = Counter(abs(t) for row in lists for t in row)
    if 0 in occurrences or sign not in occurrences or max(occurrences.values()) > 3:
        raise ValueError("normalize first")
    if any(not 1 <= len(row) <= 3 for row in lists):
        raise ValueError("lists must have length 1, 2 or 3")
    n = 0

    def pair():
        nonlocal n
        n += 2
        return n - 2, n - 1

    variables = {i: pair() for i in occurrences}
    path, links, tests, cuts = [pair()], [], [], []

    def step(other, kind, cap=None):
        a, b = path[-1], pair()
        path.append(b)
        if kind == "L":
            factors = triple(a, b, other, 1, cap)
        elif kind == "R":
            factors = triple(a, b, other, 1) + triple(a, b, other, 0, cap)
        else:
            assert kind == "D" and cap is None
            factors = triple(a, b, other, 1)
        links.append(factors)

    for row in lists:
        r, q = pair()  # two singletons, not an orientation pair
        cuts.append((r, q))
        for t in row:
            step(variables[abs(t)], "L", r)
            step(variables[abs(t)], "R", q)
        for clause in clauses(row):
            aux = pair()
            step(aux, "L", r)
            step(aux, "R", q)
            step(aux, "D")
            factors = []
            for t in clause:
                factors.extend(literal(aux, variables[abs(t)], t > 0, r, q))
            tests.append((aux, factors))
    step(variables[sign], "D")
    return Construction(n, path, variables, tests, cuts, links)

"""Exact vertex certificates for the Gaussian model with a reference level."""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def solve(rows, k):
    """Gauss-Jordan elimination on the equalities chosen for a vertex."""
    a = [list(map(F, v)) + [F(b)] for v, b in rows]
    for j in range(k):
        i = next((i for i in range(j, k) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[j] = [x/a[j][j] for x in a[j]]
        for i in range(k):
            if i != j:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    return tuple(row[-1] for row in a)


def dot(v, u):
    return sum(a*b for a, b in zip(v, u))


def vertices(k, low, high):
    e = [[int(i == j) for j in range(k)] for i in range(k)]
    cap = F(2*(k-1), k*k)
    cons = [(e[0], cap), ([-v for v in e[-1]], -low), (e[-1], high)]
    for i in range(1, k):
        cons.append(([u-v for u, v in zip(e[i], e[i-1])], 0))
    eq = ([1]*k, 1)
    out = set()
    for active in combinations(cons, k-1):
        p = solve((eq, *active), k)
        if p is not None and all(dot(v, p) <= b for v, b in cons):
            out.add(p)
    return out


def certify(low, high, w, scales):
    k = len(w)
    b = F(k-1, k*k)
    assert sum(w) > 0 and min(w) >= 0 and len(scales) == k
    assert all(0 < c <= 2 for c in scales)
    vs = vertices(k, low, high)
    assert vs
    for p in vs:
        assert sum(p) == 1 and max(p) <= 2*b and min(p) >= 0
        assert all(w[i]+k*w[j]*p[j] >= dot(w, p)
                   for i in range(k) for j in range(k) if i != j)
        assert sum(x*((2-c)*u*(1-u)-b/c) for x, c, u in zip(w, scales, p)) >= 0
    print("K =", k, "p_min in", (low, high), "vertices checked:", len(vs))


if __name__ == "__main__":
    certify(0, F(1, 3), [11,9,0], [1]*3)
    certify(0, F(1, 12), [5,5,5,2], [1]*4)
    certify(F(1, 12), F(1, 8), [23,14,14,10], [F(9,10),F(19,20),1,F(7,5)])
    certify(F(1, 8), F(1, 4), [7,3,3,3], [1]*4)
    print("PASS")

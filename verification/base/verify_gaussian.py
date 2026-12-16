"""Finite algebra in the Gaussian BAI variance proof. No floating point or libraries."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def binomial_check():
    # Coefficients of (1+x)^6 P(x/(6(1+x))) in ascending powers of x.
    def expand(poly):
        return [sum(F(c, 6**i)*comb(6-i, j-i)
                    for i,c in enumerate(poly) if i <= j) for j in range(7)]

    def prod(p, q):
        return [sum(p[i]*q[j-i] for i in range(len(p)) if 0 <= j-i < len(q))
                for j in range(len(p)+len(q)-1)]

    for lhs, scale, extra in [([1,-6,4], F(4,27), [1]),
                              ([1,-5,2], F(16,27), [1,-2,1])]:
        rhs = prod(prod([1,-2,2],[1,-2]),extra)
        diff = [x-scale*y for x,y in zip(expand(lhs),expand(rhs))]
        print("K >= 6, polynomial:", *diff)
        assert min(diff)>0


def five_check():
    # Sup of x ((q-x)_+ / (2/5-x))^2, on 0 <= x < 2/5.
    a = F(2,5)
    for q, lo, hi, cap in [
        (F(17,80), F(95,1000), F(96,1000), F(15,1000)),
        (F(31,100), F(1729,10000), F(173,1000), F(127,2000))
    ]:
        def jac(x):
            return x*x+(q-3*a)*x+a*q
        assert 0 < lo < hi < q < a
        assert jac(0)>0 and jac(lo)>0>jac(hi) and jac(q)<0
        upper = hi*((q-lo)/(a-lo))**2
        assert upper < cap
        assert 3*F(17,25)*cap < q-F(9,50)
        print("K = 5, Q =",q,"bound",upper,"<",cap)
    assert 3*F(4,5)*F(15,1000) < F(1,20)
    assert 3*F(8,25)**2 + F(1,25)**2 < F(31,100)


def translated(p, offsets):
    k = len(p)
    assert sum(p)==1 and len(offsets)==k
    rows = [[offsets[i] + int(i==j) for j in range(k)] for i in range(k)]
    assert all(r[i] - max(r[:i]+r[i+1:])==1 for i,r in enumerate(rows))
    def var(ys):
        avg=sum(a*x for a,x in zip(p,ys))
        return sum(a*(x-avg)**2 for a,x in zip(p,ys))
    v=[var(ys) for ys in zip(*rows)]
    assert len(set(v))==1 and max(v)<F(k-1,k*k)
    assert max(p)<2*F(k-1,k*k)
    print("K =",k,"variance obstruction",v[0],"<",F(k-1,k*k))


def switching():
    # Under the common change of measure, the cost of a label is affine
    # in the number of times the corresponding arm was pulled. Test every
    # reachable count vector up to symmetry for small horizons.
    checked=0
    for k in range(2,10):
        for n in range(1,17):
            live={(0,)*k}
            for step in range(n+1):
                nxt=set()
                for w in live:
                    assert sum(w)==step
                    if k*min(w) <= step-(k-1)*(n-step):
                        i,j=w[:2]
                        # Arm i gets the large suffix cost and j gets the small one.
                        assert k*(i+n-step) <= n
                        assert k*j <= n+k
                        checked+=1
                    else:
                        for i in range(k):
                            v=list(w)
                            v[i]+=1
                            nxt.add(tuple(sorted(v)))
                live=nxt
            assert not live
    print("Stopped count vectors:",checked)


binomial_check()
five_check()
translated([F(2,5),F(3,10),F(3,10)],[-F(1,40),F(1,60),F(1,60)])
translated([F(1,3),F(2,9),F(2,9),F(2,9)],[-F(1,18)]+[F(1,36)]*3)
switching()
print("PASS")

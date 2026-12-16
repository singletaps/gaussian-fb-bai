"""Rational finite mesh for the separated Gaussian minimax game, unit variance.

The value is for a FINITE deterministic game. The correction term in
the accompanying proof is needed before using it as an exponent bound.
For small K, N and mesh sizes only. No Monte Carlo simulation.
"""

import argparse
from fractions import Fraction as F
from functools import lru_cache


def terminal(state, D, gap):
    """Second-smallest cost among possible winners. State uses raw sums.

    For candidate i, fix its mean at z. Every other coordinate is projected
    onto [-D, z-gap]. This leaves a convex piecewise quadratic in z.
    """
    def constrained(i):
        lo, hi = gap-D, D
        # Sample means belong to the mesh interval. An unsampled arm has
        # zero cost, so any feasible value is optimal.
        cuts = {lo, hi}
        for j, (c, x) in enumerate(state):
            if i != j and c:
                cuts.add(min(hi, max(lo, x/c+gap)))
        cuts = sorted(cuts)

        def cost(z):
            ans = F()
            for j, (c,x) in enumerate(state):
                if not c:
                    continue
                mu = z if i==j else min(x/c, z-gap)
                ans += c*mu**2/2-x*mu
            return ans

        vals = list(map(cost, cuts))
        for l,r in zip(cuts, cuts[1:]):
            a,b = state[i]
            for j, (c,x) in enumerate(state):
                if i != j and c and x/c+gap > (l+r)/2:
                    a += c
                    b += x+c*gap
            if a and l < b/a < r:
                vals.append(cost(b/a))
        return min(vals)

    return sorted(constrained(i) for i in range(len(state)))[1]


def solve(K=3, N=5, D=F(1), gap=F(1), half=2):
    D, gap = F(D), F(gap)
    if not (K>=2 and N>=1 and half>=1 and 0 < gap <= 2*D):
        raise ValueError("need K>=2, N>=1, half>=1, 0<gap<=2D")
    grid = tuple(D*j/half for j in range(-half,half+1))

    @lru_cache(None)
    def value(state):
        if sum(c for c,_ in state)==N:
            return terminal(state,D,gap)
        choices = []
        for j,(c,x) in enumerate(state):
            if j and (c,x)==state[j-1]:
                continue
            worst = None
            for v in grid:
                child = state[:j]+((c+1,x+v),)+state[j+1:]
                cand = v*v/2+value(tuple(sorted(child)))
                if worst is None or cand < worst:
                    worst = cand
            choices.append(worst)
        return max(choices)

    ans = value(((0,F()),)*K)/N
    # Mesh contribution only. Time discretization error is 2 sqrt(rad).
    rad = K*(D**4/4+D**2)*(1+D**2)/N
    return ans, D**2/half, rad, value.cache_info().currsize


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--K",type=int,default=3)
    parser.add_argument("--N",type=int,default=5)
    parser.add_argument("--D",type=F,default=F(1))
    parser.add_argument("--gap",type=F,default=F(1))
    parser.add_argument("--half",type=int,default=2,
                        help="number of grid intervals per half of [-D,D]")
    args=parser.parse_args()
    val,mesh,rad,states=solve(**vars(args))
    print("Finite game only (nats),",vars(args))
    print("value =",val,"states =",states)
    print("mesh error <=",mesh,"time error <= 2 sqrt(",rad,")")

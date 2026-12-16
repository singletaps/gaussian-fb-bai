"""The minimax game uses raw statistics internally. Verify with separate enumeration."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from gaussian_game import terminal, solve

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def direct(state):
    # Unit box, unit gap. With at most three samples, each unconstrained
    # minimizer and each breakpoint is on the 1/6 grid. Directly enumerate
    # every feasible vector at that resolution.
    D=F(1)
    gap=F(1)
    den=lcm(1,2,3)
    grid=[F(i,den) for i in range(-den,den+1)]
    best={}
    for mu in product(grid,repeat=len(state)):
        top=max(mu)
        i=mu.index(top)
        if top-max(mu[:i]+mu[i+1:])<gap:
            continue
        cost=sum(c*y*y/2-x*y for (c,x),y in zip(state,mu))
        if i not in best or cost<best[i]:
            best[i]=cost
    assert len(best)==len(state)
    return sorted(best.values())[1]


options = [(c,F(z)) for c in range(4) for z in range(-c,c+1)]
tested=0
for state in product(options,repeat=3):
    if sum(x[0] for x in state)>3 or tuple(sorted(state))!=state:
        continue
    v=terminal(state,F(1),F(1))
    assert direct(state)==v
    tested+=1
print("Three-arm terminal checks:",tested)
for n in (2,4,6):
    v,_,_,_=solve(K=2,N=n,half=2)
    assert v==F(1,8)
print("Two-arm even budgets checked at 1/8")
for k,half in ((3,2),(4,1)):
    v,mesh,rad,count=solve(K=k,N=5,half=half)
    print("Finite mesh game K =",k,"N = 5, half =",half,"value",v,
          "states",count,"mesh allowance",mesh,"time allowance 2 sqrt(",rad,")")
print("PASS")

"""OpenAI Codex. Bound unavoidable residual variance after prescribing an edge."""
from itertools import combinations
from math import lcm

from two_four_low import full_stars


def possible(rows,known,q,residual,s):
    """Can an even-even edge occur? False certifies impossibility."""
    if any(rows[a][1]*rows[b][1] for a,b in known):
        return True
    n=sum(residual)//2
    scale=n*lcm(*(x.denominator for x in q))
    cost=[int(x*scale) for x in q]
    stubs=sorted((x,i) for i,(x,k) in enumerate(zip(cost,residual)) for _ in range(k))
    mean=sum(x for x,_ in stubs)//n
    assert n*mean == sum(x for x,_ in stubs)
    for i,j in combinations([v for v,(d,u) in enumerate(rows) if u and residual[v]],2):
        others=stubs.copy()
        others.remove((cost[i],i))
        others.remove((cost[j],j))
        low=(cost[i]+cost[j]-mean)**2
        low+=sum((others[t][0]+others[-1-t][0]-mean)**2 for t in range(n-1))
        if 4*low <= 3*s*scale**2:
            return True
    return False


def audit():
    table={}
    for i,star in enumerate(full_stars(27)):
        rows,known,q,residual,s,vs=star
        if not all(u==d%2-1 for d,u in rows) or vs != [(-1,)*9+(0,)*14]:
            table.setdefault(("other labels",None),[]).append(i)
            continue
        profile=tuple(sum(d==j for d,u in rows) for j in range(5))
        table.setdefault((profile,possible(*star[:-1])),[]).append(i)
    print(table,flush=True)
    return table


if __name__ == '__main__':
    audit()

"""OpenAI Codex. Implications on partner edges across repeated domain revisions."""
from functools import lru_cache
from itertools import combinations

@lru_cache(16384)
def consensus(attributes,degree,forced,eligible,wants):
    free=tuple(i for i in range(len(attributes))if (eligible^forced)>>i&1)
    need=degree-forced.bit_count()
    if need<0 or need>len(free):return None
    rest=tuple(x-sum(r[j]for i,r in enumerate(attributes)if forced>>i&1)
               for j,x in enumerate(wants))
    lower=upper=None
    for choice in combinations(free,need):
        if any(sum(attributes[i][j]for i in choice)!=x for j,x in enumerate(rest)):continue
        mask=forced+sum(1<<i for i in choice)
        lower=mask if lower is None else lower&mask
        upper=mask if upper is None else upper|mask
    return None if lower is None else (lower,upper)

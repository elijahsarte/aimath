"""OpenAI Codex. Test a color-independent necessary condition for a critical star."""
from itertools import combinations


def lower(rows, h):
    """Rows give incidence with u, v and the remaining missing-color count."""
    common = sorted((d for u,v,d in rows if u and v),reverse=True)
    left = sorted((d for u,v,d in rows if u and not v),reverse=True)
    right = sorted((d for u,v,d in rows if v and not u),reverse=True)
    return min(sum(common[i:])+sum(left[h-i:])+sum(right[h-i:])
               for i in range(min(len(common),h)+1))


def brute(rows,h):
    a=[i for i,(u,v,d) in enumerate(rows) if u]
    b=[i for i,(u,v,d) in enumerate(rows) if v]
    return min(sum(rows[i][2] for i in (set(a)-set(x))|(set(b)-set(y)))
               for x in combinations(a,min(h,len(a)))
               for y in combinations(b,min(h,len(b))))


if __name__=='__main__':
    from itertools import combinations_with_replacement
    labels=[(u,v,d) for u,v in [(0,1),(1,0),(1,1)] for d in range(4)]
    count=0
    for rows in combinations_with_replacement(labels,5):
        for h in range(3):
            assert lower(rows,h)==brute(rows,h)
            count+=1
    print(count,'minimum residual sums')

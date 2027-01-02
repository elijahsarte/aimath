"""OpenAI Codex. Split only the four tight curvature intervals."""
from section_derivative_disk import Q, LIFT, OFFSET, samples, rows_from_reflection, refined, cap, test


def split(limits):
    out = limits.copy()
    for i in (112, 141, 269, 492):
        c,w,y = limits[i]
        lo, hi = sorted((y, limits[i+1][2]))
        grid = [lo+(hi-lo)*k/16 for k in range(17)]
        b = Q(round(82+6*hi), 100)
        upper = max(cap(a,z,b) for a,z in zip(grid,grid[1:]))
        out[i] = min(c,upper), w, y
        print(i, float(c), float(upper), flush=True)
    return out


if __name__ == '__main__':
    assert __debug__
    rows = rows_from_reflection(samples())
    assert len(rows)==508 and all(m>=0 for _,row in rows for _,m in row)
    limits = split(refined(rows))
    target = Q('.448602301402')
    assert test(rows, limits, target, LIFT, OFFSET)
    print('target',target,'threshold',LIFT,'offset',OFFSET,flush=True)
    for threshold in (LIFT, Q('.44860233'),Q('.44860235')):
        low,high=448602291402,448602400000
        if not test(rows,limits,Q(low,10**12),threshold,OFFSET):
            continue
        while high-low>1:
            mid = (high+low)//2
            if test(rows,limits,Q(mid,10**12),threshold,OFFSET):
                low = mid
            else:
                high = mid
        assert test(rows,limits,Q(low,10**12),threshold,OFFSET)
        assert not test(rows,limits,Q(high,10**12),threshold,OFFSET)
        print('threshold',threshold,'passes',low,'fails',high,'in units of 1e-12',flush=True)

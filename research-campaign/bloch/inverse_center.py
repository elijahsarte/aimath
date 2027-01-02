"""OpenAI Codex. Exact center optimization between two opposed arcs."""
from inverse_split import split, samples, rows_from_reflection, refined, OFFSET, test, LIFT
from sample_center import THRESHOLD, Q
from unequal_affine_center import interval_passes

UNIT=10**13
TARGET=Q(".448602319615")
CENTER=Q(".0536560154153")


def bracket(rows,limits,offset=OFFSET):
    assert len(rows)==len(limits)==508
    assert all(m>=0 for _,row in rows for _,m in row)
    assert all(c>Q('.449') and 0<w<1 for c,w,_ in limits)
    lo,hi=448602318309,449000000000
    center=offset
    assert test(rows,limits,LIFT,LIFT,center)
    for i,sign in [(112,1),(269,-1)]:
        assert all(sign*limits[j][2]>0 for j in (i,i+1))

    def propose(k):
        target=Q(k,10**12)
        low,high=UNIT//25,UNIT//15
        while high-low>1:
            z=(high+low)//2
            if interval_passes(rows,limits,112,target,Q(z,UNIT)):
                high=z
            else:
                low=z
        if not interval_passes(rows,limits,112,target,Q(high,UNIT)):
            return None
        if not interval_passes(rows,limits,269,target,Q(high,UNIT)):
            return None
        return Q(high,UNIT)

    while hi>lo+1:
        mid=(hi+lo)//2
        u=propose(mid)
        if u is None:
            hi=mid
        else:
            center=u
            lo=mid
    cutoff=Q(lo,10**12)
    weak=[i for i in range(508) if not interval_passes(rows,limits,i,cutoff,center)]
    print('candidate',lo,center,'remaining',weak,flush=True)
    if weak:
        for i in weak:
            print(i,float(limits[i][0]),float(limits[i][2]),flush=True)
        return None
    assert test(rows,limits,cutoff,cutoff,center)
    return cutoff,center


def strengthened(rows):
    from inverse_hardy import arc,params
    limits=split(refined(rows))
    for i in (112,141,269,492):
        c,w,y=limits[i]
        k=Q('4.3734') if i in (112,141) else Q('2.2024')
        assert arc(rows,i,params(i),64)<k<c
        limits[i]=k,w,y
    return limits


if __name__=='__main__':
    assert __debug__
    rows=rows_from_reflection(samples())
    limits=strengthened(rows)
    assert bracket(rows,limits)==(TARGET,CENTER)
    print("shifted passed",TARGET,CENTER,flush=True)

"""OpenAI Codex. Pair quotient screen for quintic order fourteen."""
from cycle_census import profiles,low_catalog
from itertools import product
from math import comb

def blockers(ds):
    assert ds[0]==2 and ds[1]<=3
    pair=ds[:2]
    D=sum(5-d for d in ds)
    assert D>=10
    for low,_ in low_catalog(ds,14):
        for mask in range(0,1<<len(ds),4):
            inside=[i for i in range(len(ds)) if mask>>i&1]
            defect=sum(5-ds[i] for i in inside)
            cut=8-D+defect
            # A strict excess after the merge requires d(A)+c <= 8.
            # A nontrivial two-cut has a saturated side, so cannot qualify.
            if cut<3:
                continue
            assert cut==3 and D-defect==5 and ds[1]==3
            assert inside==list(range(2,len(ds)))
            for b in (2,4,6):
                majors=b-len(inside)
                if majors<0 or majors>14-len(ds):
                    continue
                ll=sum(i in inside and j in inside for i,j in low)
                # Enumerate possible low contacts for one major in B.
                cap=max(sum(t) for t in product(range(2),repeat=len(inside))
                        if all(not x or sum(t)<ds[i] for i,x in zip(inside,t)))
                bound=ll+majors*cap+comb(majors,2)
                if 2*bound>=5*b-defect-3:
                    yield low,b,defect,bound

if __name__=='__main__':
    assert __debug__
    done=[]
    for ds,*_ in profiles(5,14):
        if ds[0]==2 and ds[1]<=3 and sum(5-d for d in ds)>=10:
            bad=list(blockers(ds))
            assert not bad,(ds,bad[:2])
            done.append("".join(map(str,ds)))
    assert len(done)==len(set(done))==14
    print("PASS",*done)

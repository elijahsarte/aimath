"""OpenAI Codex. Conditional exact section-one replay with the stronger shifted cap."""
from functools import lru_cache
from tempfile import TemporaryDirectory

from section_double_zero import RAISED, verify
from section_dual_curved import check, base
from section_quadratic_frontier import (Q, R, STRIP_START, section_values,
    point_lower52, reprice, interval_lower, third_cap, corners)
from moving import envelope


def run():
    verify()
    target,cells,_,plain,conditional,values,score=section_values()
    weak=sorted(c for c in cells if score(c)<target)
    assert len(cells)==37 and len(weak)==4

    @lru_cache(None)
    def price(key):
        raw=point_lower52(plain[key],R) if key in plain else Q(-1)
        return reprice(key,raw,conditional.get(key),RAISED,STRIP_START)

    with TemporaryDirectory() as tmp:
        for key,record in check(tmp):
            lifted=base.replay_score(record,RAISED)
            assert lifted>target and lifted>price(key)
            values[key]=max(values[key],lifted)
            print('lifted margin floor x 10^20',key,(lifted-target)*10**20//1,flush=True)
    coordinates=set(plain)|set(conditional)
    for cell in weak:
        left,right,bottom,top=cell
        if left==0:
            a=Q(33,4000)
            assert a>right
            anchor=interval_lower(price((a,bottom)),price((a,top)),
                                  envelope((a,a,bottom,top),1),top-bottom)
            margin=anchor-target-third_cap(a,bottom,top)*a**3/6
            print('uniform anchor',a,'margin floor x 10^20',margin*10**20//1,flush=True)
            assert margin>0
            continue
        for key in corners(cell):
            t,v=key
            values[key]=max(values[key],price(key))
            if values[key]<target:
                options=sorted(a for a,y in coordinates if y==v and t<a<=Q('.1'))
                for a in options:
                    bound=RAISED+(price((a,v))-RAISED)*(t/a)**2-third_cap(a,v)*t*t*(a-t)/6
                    values[key]=max(values[key],bound)
        margin=score(cell)-target
        print('cell',cell,'margin floor x 10^20',margin*10**20//1,flush=True)
        assert margin>=0
    assert all(score(c)>=target for c in cells if c!=weak[0])
    print('section one',len(cells),target,RAISED,flush=True)


if __name__=='__main__':
    run()

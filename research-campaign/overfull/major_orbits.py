"""OpenAI Codex. Verify the final quintic strata by direct major graph orbits."""
from triple_three import (core,incidence,ordered_count,image,low_catalog,lifts,overfull_witness,
                          factorial,prod,Counter,census)
import ctypes as C
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,sys

callback=C.CFUNCTYPE(C.c_int,C.c_int,C.POINTER(C.c_uint8),C.c_int)

@callback
def fallback(n,arr,weight):
    try:
        e=tuple(sorted((arr[2*i],arr[2*i+1]) for i in range(n)))
        d=core.degrees(13,e)
        assert core.val(13,e,d,5) and max(d)==5 and weight>0
        c=core.matching_color(13,e,5)
        if c is None:
            c=core.checked_coloring(13,e,5)
        if c is not None:
            assert core.verify_coloring(13,e,5,c)
            return 1
        m=overfull_witness(13,e,5)
        assert m and m.bit_count()%2 and sum((m>>u&1)*(m>>v&1) for u,v in e)>5*(m.bit_count()//2)
        return 2
    except BaseException:
        import traceback
        traceback.print_exc()
        return -1

def stratum(ds,idx,fn):
    low=list(low_catalog(ds,13))[idx][0]
    r=len(ds)
    n=13-r
    dem=tuple(d-x for d,x in zip(ds,core.degrees(r,low)))
    todo=set(incidence(ds,n,dem))
    autos=[p for p in core.perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low)]
    maps=[tuple(image(m,p) for m in range(1<<r)) for p in autos]
    labels=reps=graphs=over=ordered=misses=blocks=0
    for seed in sorted(todo):
        if seed not in todo:
            continue
        images={tuple(f[m] for m in seed) for f in maps}
        orb={tuple(sorted(t)) for t in images}
        assert orb<=todo
        todo-=orb
        group=sorted({p for t in images if tuple(sorted(t))==seed for p in lifts(t,seed)})
        assert group and all(sorted(p)==list(range(n)) for p in group)
        e=tuple(sorted(low+tuple((i,r+j) for j,m in enumerate(seed) for i in range(r) if m>>i&1)))
        assert core.degrees(13,e)==list(ds)+[m.bit_count() for m in seed]
        assert len(set(e))==len(e) and max(m.bit_count() for m in seed)<=3
        # Each major has at least two major neighbors, so the major-major
        # inequalities hold even after excluding the other endpoint.
        degrees=list(ds)+[5]*n
        major_neighbors=list(dem)+[5-m.bit_count() for m in seed]
        assert min(major_neighbors[r:])>=2
        assert all(major_neighbors[u]-int(v>=r)>=6-degrees[v]
                   for a,b in e for u,v in ((a,b),(b,a)))
        totals=(C.c_uint64*5)()
        fn(n,len(e),bytes(t for edge in e for t in edge),len(group),
           bytes(i for p in group for i in p),fallback,totals)
        raw,covered,count,miss,bad=totals
        assert raw==covered==core.degree_count(tuple(sorted(5-m.bit_count() for m in seed)))
        mult=factorial(n)//prod(factorial(x) for x in Counter(seed).values())
        graphs+=raw*len(orb)
        ordered+=mult*len(orb)
        labels+=raw*len(orb)*mult
        reps+=count
        misses+=miss
        over+=bad*len(orb)
        blocks+=1
        if blocks%100==0:
            print('progress',idx,blocks,reps,flush=True)
    assert not todo and ordered==ordered_count(ds,n,dem)
    assert (labels,reps)==census(ds,low)
    print('PASS',ds,idx,blocks,labels,reps,graphs,over,misses,flush=True)
    return labels,reps,graphs,over

def run(ds,indices):
    assert __debug__ and ds in ((3,3,3,4),(3,4,4,4),(4,)*5,(2,3,4,4))
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'major.so'
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror','-fPIC','-shared',
                        str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)],check=True)
        fn=C.CDLL(str(lib)).classify
        fn.argtypes=[C.c_int,C.c_int,C.c_char_p,C.c_int,C.c_char_p,callback,C.POINTER(C.c_uint64)]
        fn.restype=None
        all_ids=list(range(len(list(low_catalog(ds,13)))))
        rows=[stratum(ds,i,fn) for i in indices or all_ids]
        if not indices:
            print('COMPLETE',ds,list(map(sum,zip(*rows))),flush=True)

if __name__=='__main__':
    run(tuple(map(int,sys.argv[1])),list(map(int,sys.argv[2:])))

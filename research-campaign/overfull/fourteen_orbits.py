"""OpenAI Codex. Verify order-14 quintic profiles by direct major graph orbits."""
from fourteen_census import count as census,remaining
from triple_three import (core,incidence,ordered_count,image,low_catalog,lifts,overfull_witness,
                          factorial,prod,Counter)
import ctypes as C
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,sys

callback=C.CFUNCTYPE(C.c_int,C.c_int,C.POINTER(C.c_uint8),C.c_int)

@callback
def fallback(n,arr,weight):
    try:
        e=tuple(sorted((arr[2*i],arr[2*i+1]) for i in range(n)))
        d=core.degrees(14,e)
        assert core.val(14,e,d,5) and max(d)==5 and weight>0
        c=core.matching_color(14,e,5)
        if c is None:
            c=core.checked_coloring(14,e,5)
        if c is not None:
            assert core.verify_coloring(14,e,5,c)
            return 1
        m=overfull_witness(14,e,5)
        assert m and m.bit_count()%2 and sum((m>>u&1)*(m>>v&1) for u,v in e)>5*(m.bit_count()//2)
        return 2
    except BaseException:
        import traceback
        traceback.print_exc()
        return -1

def stratum(ds,idx,fn):
    low=list(low_catalog(ds,14))[idx][0]
    r=len(ds)
    n=14-r
    dem=tuple(d-x for d,x in zip(ds,core.degrees(r,low)))
    if not census(ds,low,14)[0]:
        print('EMPTY',ds,idx,flush=True)
        return 0,0,0,0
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
        assert core.degrees(14,e)==list(ds)+[m.bit_count() for m in seed]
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
    assert (labels,reps)==census(ds,low,14)
    print('PASS',ds,idx,blocks,labels,reps,graphs,over,misses,flush=True)
    return labels,reps,graphs,over

def run(ds,indices,specialize=None):
    assert __debug__ and ds in remaining() and 6<=14-len(ds)<=11
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'major.so'
        folder=Path(__file__).parent
        source=(folder/'major_orbits.cpp').read_text()
        hint=(folder/'matching_hint.cpp').read_text()
        # Specialize both translation units in memory, retaining all assertions.
        import re
        wide=lambda x: re.sub(r'\b13\b','14',x).replace('32','35')
        hint=wide(hint)
        source=wide(source).replace('edges[64]','edges[70]').replace('[10]','[11]')
        source=source.replace('array<U,45>','array<U,55>').replace('n<=9','n<=11')
        assert 'n<=11' in source and 'edges[70]' in source and 'adj[14]' in hint
        if specialize is not None:
            source=specialize(source)
        cpp=Path(tmp)/'fourteen.cpp'
        cpp.write_text(source.replace('#include "matching_hint.cpp"',hint))
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror','-fPIC','-shared',
                        str(cpp),'-o',str(lib)],check=True)
        fn=C.CDLL(str(lib)).classify
        fn.argtypes=[C.c_int,C.c_int,C.c_char_p,C.c_int,C.c_char_p,callback,C.POINTER(C.c_uint64)]
        fn.restype=None
        all_ids=list(range(len(list(low_catalog(ds,14)))))
        rows=[stratum(ds,i,fn) for i in indices or all_ids]
        if not indices:
            print('COMPLETE',ds,list(map(sum,zip(*rows))),flush=True)

if __name__=='__main__':
    run(tuple(map(int,sys.argv[1])),list(map(int,sys.argv[2:])))

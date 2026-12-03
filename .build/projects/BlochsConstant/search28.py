"""Budgeted frontier continuation with exact checkpoint verification and bisection."""
from discover24 import *
from search27 import frontier as frontier27
from adaptive_cover22 import atomic_write
from adaptive_cover19 import split
from rotated28 import cell_lower

def frontier():
    records,_=frontier27(); d=json.loads((ROOT/'joint_extension27.json').read_text())
    return records+d['records'],parse_cells(d['uncovered'])

def key(r):return Q(r['t']),Q(r['v'])
def stronger(k):
    t,v=k;_,dual,extra=j.discover(t,v,10)
    r={'t':str(t),'v':str(v),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'}
    return r,point_lower(r)

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--budget',type=int,default=100);p.add_argument('--workers',type=int,default=3);p.add_argument('--depth',type=int,default=3);p.add_argument('--strong',action='store_true');a=p.parse_args()
    assert a.budget>=0 and a.depth>=0
    records,parents=frontier();old={key(r):r for r in records}; path=ROOT/'search28_results.json';new={key(r):r for r in json.loads(path.read_text())} if path.exists() else ({key(r):r for r in json.loads((ROOT/'joint_extension28.json').read_text())['records']} if (ROOT/'joint_extension28.json').exists() else {})
    new={k:r for k,r in new.items() if k not in old}; vals={};allrec={**old,**new}; tried=set();spent=0
    def value(k):
        if k not in vals and k in allrec:vals[k]=point_lower(allrec[k])
        return vals.get(k)
    def inspect(c,depth):
        if not all(value(k) is not None for k in corners(c)):return [],[(c,depth)]
        if cell_lower(c,vals)>=TARGET:return [c],[]
        if depth and min(vals[k] for k in corners(c))>=TARGET:
            yes=[];no=[]
            for child in split(c):
                y,n=inspect(child,depth-1);yes+=y;no+=n
            return yes,no
        return [],[(c,depth)]
    with ProcessPoolExecutor(max_workers=a.workers) as pool:
        while True:
            good=[];pending=[]
            for c in parents:
                y,n=inspect(c,a.depth);good+=y;pending+=n
            print('spent',spent,'accepted',len(good),'resolved',float(1-(area(parents)-area(good))/Q(3,5)),flush=True)
            atomic_write(ROOT/'search28_partition.json',{'cells':[list(map(str,c)) for c in good],'uncovered':[list(map(str,c)) for c,_ in pending]})
            pending.sort(key=lambda cd:(sum(k not in allrec for k in corners(cd[0])),-area([cd[0]]),cd[0]))
            todo=list(dict.fromkeys(k for c,_ in pending for k in corners(c) if k not in allrec))
            strong=False
            if a.strong:
                retry=list(dict.fromkeys(k for c,_ in pending for k in corners(c) if k in vals and vals[k]<TARGET and k not in tried and k not in old));
                if retry:todo=retry;strong=True
            batch=todo[:min(24,a.budget-spent)]
            if not batch:break
            tasks=batch if strong else [task(k,list(allrec.values())) for k in batch]
            for r,v in pool.map(stronger if strong else solve,tasks):
                k=key(r);tried.add(k);spent+=1
                if k not in vals or v>vals[k]:new[k]=r;allrec[k]=r;vals[k]=v
                atomic_write(path,list(new.values()))
if __name__=='__main__':
    os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1';main()

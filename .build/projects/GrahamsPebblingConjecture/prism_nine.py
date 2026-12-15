"""Reduce odd two-pebbling in nine-vertex prisms to small terminal families."""
from collections import Counter,defaultdict
from itertools import combinations
from finite_checks import adjacency, compositions, prism, solver
from nine_checks import representatives
from nine_star import classify
from prism_seed import exceptional


def residuals(profiles,m):
    groups=defaultdict(dict)
    for core,miss in profiles.items():
        groups[tuple(x%2 for x in core)][tuple(x//2 for x in core)]=miss
    for parity,group in groups.items():
        sites=[i for i in range(9) if any(q[i] for q in group)]
        def expand(c):
            return tuple(c[sites.index(i)] if i in sites else 0 for i in range(9))
        for c in compositions(4+m,len(sites)):
            spare=set(range(9))
            b=expand(c)
            for z in compositions(4,len(sites)):
                if any(x>y for x,y in zip(z,c,strict=True)):
                    continue
                q=expand(z)
                if q not in group:
                    break
                miss=group[q]
                spare.intersection_update(miss)
                if any(x>y and j not in miss for j,(x,y) in enumerate(zip(b,q,strict=True))):
                    spare.clear()
            else:
                yield tuple(2*x+y for x,y in zip(b,parity,strict=True)),spare


def cases(r,profiles):
    for m in range(10):
        for donor,spare in residuals(profiles,m):
            for extra in [None,*sorted(spare)]:
                n=9-m-(2 if extra is not None else 0)
                if n<0:
                    continue
                for single in combinations([x for x in range(9) if x not in (r,extra)],n):
                    a=tuple(3 if x==extra else int(x in single) for x in range(9))
                    if any(v and j not in spare for j,v in enumerate(a)) and extra is not None:
                        continue
                    yield a,donor


def check():
    totals=Counter()
    for index,(edges,_) in representatives().items():
        rows=adjacency(9,((a-1,b-1) for a,b in edges))
        for r in range(9):
            cores,_=exceptional(rows,r,2,10)
            profiles=classify(rows,r,cores)
            totals.update(roots=1,cores=len(cores))
            if not profiles:
                continue
            two=solver(rows,r,2)
            for core in profiles:
                for i in range(9):
                    if not two(tuple(x+int(j==i) for j,x in enumerate(core))):
                        raise ValueError(('Internal extension',index,r,core,i))
            missed=[]
            for a,d in cases(r,profiles):
                if sum((x+1)//2 for x in a+d)!=19 or any(x and not x%2 for x in a+d):
                    raise ValueError((a,d))
                totals['cases']+=1
                if not two(tuple(x+y//2 for x,y in zip(a,d,strict=True))):
                    missed.append(a+d)
            two.cache_clear()
            totals['missed']+=len(missed)
            print(index,r,len(missed),totals,flush=True)
            yield index,r,rows,missed
    if totals!=dict(roots=171,cores=86,cases=39936,missed=10518):
        raise ValueError(totals)


def split_trials(rows,r,missed):
    one=solver(rows,r,1)
    for c in missed:
        a,d=c[:9],c[9:]
        b=[x//2 for x in d]
        sites=[i for i in range(9) if b[i]]
        # Leave five pairs in D. Its unchanged parity has six ones,
        # so its ceiling mass is eleven and it can deliver unaided.
        if sum(x%2 for x in d)!=6:
            raise ValueError(('Parity mismatch',c))
        for part in compositions(5,len(sites)):
            kept=[part[sites.index(j)] if j in sites else 0 for j in range(9)]
            if any(x>y for x,y in zip(kept,b,strict=True)):
                continue
            new=tuple(x+y-z for x,y,z in zip(a,b,kept,strict=True))
            if one(new):
                break
        else:
            yield c
    one.cache_clear()


def verify():
    from pathlib import Path
    from subprocess import run
    from tempfile import TemporaryDirectory
    from prism_square import replay
    here=Path(__file__).resolve().parent
    count=0
    with TemporaryDirectory(dir=here) as folder:
        src=Path(folder)/'price18.cpp'
        exe=Path(folder)/'price18'
        src.write_text((here/'prism_price.cpp').read_text().replace('16','18'))
        run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',str(src),'-o',str(exe)],check=True)
        for i,r,g,missed in check():
            trials=list(split_trials(g,r,missed))
            rows=prism(g)
            header=str(r)+'\n'+''.join('0 '+' '.join(str(int(x in row))
                for x in range(18))+'\n' for row in rows)
            data=header+str(len(trials))+'\n'+'\n'.join(' '.join(map(str,c)) for c in trials)+'\n'
            result=run([str(exe)],input=data,text=True,capture_output=True,check=True)
            for c,line in zip(trials,result.stdout.splitlines(),strict=True):
                price,*moves=map(int,line.split())
                if price>max(c):
                    raise ValueError(('Unresolved',i,r,c,price))
                replay(rows,r,c,2,moves)
                count+=1
    if count!=502:
        raise ValueError(count)
    print('Replayed',count,'terminal prism witnesses')


if __name__=='__main__':
    verify()

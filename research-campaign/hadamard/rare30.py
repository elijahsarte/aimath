"""OpenAI Codex. Modular elimination of the three smallest 30-edge remainders."""
from fixed30 import checkrow,assignments,blocks,size,Counter,groups
from bulk_mod import dag,node,base,tempfile,subprocess
from color_mod import reduced
from pathlib import Path


def reconstruct(id,order,path,edges):
    n,k,*rows=dag[id]
    assert len(order)==n
    if not n:
        assert not path and len(edges)==30
        yield edges
        return
    while rows:
        child,d=rows[:2]
        targets=rows[2:2+d]
        indices=rows[2+d:2+d+n-1]
        rows=rows[2+d+n-1:]
        if not path or path[0]==0:
            extra=[(order[0],order[j]) for j in targets]
            yield from reconstruct(child,[order[i]for i in indices[:dag[child][0]]],path[1:],edges+extra)
        if path:
            if path[0]==0:return
            path=[path[0]-1]+path[1:]
    assert not path


def replay():
    assert __debug__
    tasks=[]
    setups=[]
    number=Counter()
    for i,r,kinds,row in blocks():
        if i not in (15,19,20):continue
        assert all(v%4==3 for v in r)
        for fixed in assignments(kinds,row):
            d=checkrow(kinds,row,fixed)
            cells,order=groups(fixed,d)
            count=size(cells)
            number[i]+=count
            if count:
                setups.append((i,r,order,[(a,b) for a,adj in enumerate(fixed)for b in adj if a<b]))
                tasks.append([len(tasks),node(cells),count,*reduced(order,r,fixed)])
    assert number=={15:61545057,19:144377934,20:54161120}
    replay_tasks(tasks,setups,number)


def replay_tasks(tasks,setups,number):
    assert __debug__ and len(tasks)==len(setups)
    assert sum(t[2] for t in tasks)==sum(number.values())
    data=''.join(' '.join(map(str,row))+'\n' for row in [[len(dag)],*dag,*tasks])
    print(len(tasks),len(dag),number,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'bulk'
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(base/'typed_mod.cpp'),'-o',str(binary)],check=True)
        result=subprocess.run([str(binary)],input=data,text=True,stdout=subprocess.PIPE,check=True)
        lines=result.stdout.splitlines()
        from completion28 import reduce
        from shape_four import solve
        from math import isqrt
        singular=Counter()
        square_cases=[]
        misses=0
        prefixes=set()
        for line in lines:
            if not line.startswith('check '):continue
            number,*path=map(int,line.split()[1:])
            assert 0<=number<len(tasks) and all(a>=0 for a in path)
            assert (number,*path) not in prefixes
            prefixes.add((number,*path))
            i,r,order,edges=setups[number]
            before=misses
            for graph in reconstruct(tasks[number][1],order,path,edges):
                misses+=1
                assert len(set(tuple(sorted(e)) for e in graph))==30
                assert all(0<=u<23 and 0<=v<23 and u!=v for u,v in graph)
                H=[[23*(24*(a==b)-1)-x*y for b,y in enumerate(r)]for a,x in enumerate(r)]
                for a,b in graph:H[max(a,b)][min(a,b)]+=92
                if not reduce(H,23,0):
                    R=[[24*(a==b)-1 for a in range(23)]for b in range(23)]
                    for a,b in graph:
                        assert a!=b and R[a][b]==-1
                        R[a][b]=R[b][a]=3
                    x,D=solve(R,r)
                    if sum(a*b for a,b in zip(r,x))==23*D:
                        if i==18 and isqrt(D)**2==D:
                            from mid_square import reject
                            square_cases.append(reject(R,r))
                        else:
                            singular[i,D]+=1
            assert misses>before
        print('independent fallback',misses,sum(singular.values()),square_cases,flush=True)
        assert all(isqrt(D)**2!=D for i,D in singular)
        assert [list(map(int,line.split())) for line in lines if not line.startswith('check ')]==[[i,t[2]]for i,t in enumerate(tasks)]
    print('PASS',len(tasks),len(dag),sum(t[2]for t in tasks))
    return square_cases


if __name__=='__main__':replay()

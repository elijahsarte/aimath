"""OpenAI Codex. Generate the cell recursion in Python, replay it modulo P in C++."""
from pathlib import Path
from collections import defaultdict
from itertools import permutations,product
from functools import lru_cache
from completion28 import branches,size
import json,subprocess,sys,tempfile

P=2147483647
base=Path(__file__).parent
dag=[]

@lru_cache(None)
def node(c):
    n=sum(t for t,d in c)
    steps=[]
    if c:
        d=c[0][1]
        for picks,new in branches(c):
            if not size(new):continue
            selected=[]
            groups=[]
            done=[]
            a=1
            for j,((t,h),p)in enumerate(zip(c,picks)):
                t-=j==0
                selected.extend(range(a,a+p))
                if t>p:groups.append((t-p,h,a+p))
                if p and h>1:groups.append((p,h-1,a))
                if p and h==1:done.extend(range(a,a+p))
                a+=t
            assert len(selected)==d and min(selected)>0 and max(selected)<n
            assert sorted((t,h)for t,h,a in groups)==list(new)
            order=[k for t,h,a in sorted(groups) for k in range(a,a+t)]+done
            assert sorted(order)==list(range(1,n))
            steps.append([node(new),d,*selected,*order])
    dag.append([n,len(steps),*(a for step in steps for a in step)])
    return len(dag)-1


def reduced(n,r,fixed):
    groups=defaultdict(list)
    for j in range(n,23):
        nbr=tuple(a for a,b in fixed if b==j)
        if len(nbr)<3:groups[nbr].append(j)
    cells=sorted((len(v),3-len(k),v) for k,v in groups.items())
    order=[j for t,d,g in cells for j in g]
    k=len(order)
    order.extend(sorted(set(range(23))-set(order)))
    H=[[((23*(24*(i==j)-1+4*([min(i,j),max(i,j)] in fixed))-r[i]*r[j])//4)%P
        for j in order]for i in order]
    for i in reversed(range(k,23)):
        u=pow(H[i][i],-1,P)
        for j in range(i):
            b=H[j][i]*u%P
            for l in range(i):
                H[j][l]=(H[j][l]-b*H[i][l])%P
    return tuple((t,d) for t,d,v in cells),[H[i][j]for i in range(k)for j in range(k)]


def canonical(n,r,fixed):
    assert set(r[n:])=={-1}
    classes=[tuple(j for j in range(n) if r[j]==x) for x in sorted(set(r[:n]))]
    def encode(order):
        perm={j:i for i,j in enumerate(order)}
        special=sorted(tuple(sorted((perm[i],perm[j])))for i,j in fixed if j<n)
        bulk=sorted(tuple(sorted(perm[i] for i,k in fixed if k==j)) for j in range(n,23))
        return tuple(r[j]for j in order),tuple(special),tuple(bulk)
    return min(encode(sum(groups,())) for groups in product(*(permutations(c) for c in classes)))


def replay(lo=0,hi=86):
    records=json.loads((base/'bulk35.json').read_text())
    assert len(records)==86
    seen={}
    tasks=[]
    for idx,(p,n,r,fixed,num) in enumerate(records):
        code=canonical(n,r,fixed)
        c,H=reduced(n,r,fixed)
        assert num==size(c)
        if code in seen:continue
        seen[code]=idx
        if lo<=idx<hi:tasks.append([idx,node(c),num,*H])
    assert len(seen)==37
    print(len(tasks),len(dag),sum(t[2] for t in tasks),flush=True)
    data=''.join(' '.join(map(str,row))+'\n' for row in [[len(dag)],*dag,*tasks])
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'bulk'
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(base/'bulk_mod.cpp'),'-o',str(binary)],check=True)
        with subprocess.Popen([str(binary)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
            p.stdin.write(data)
            p.stdin.close()
            for task in tasks:
                line=p.stdout.readline().strip()
                assert list(map(int,line.split()))==[task[0],task[2]]
                print(line,flush=True)
            assert p.wait()==0
    print('PASS',lo,hi,flush=True)

if __name__=='__main__':replay(*map(int,sys.argv[1:]))

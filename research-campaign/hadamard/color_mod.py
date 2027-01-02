"""OpenAI Codex. Replay every bipartite completion after the 34-edge split."""
from color34 import kept,prepare,branches,size,lru_cache,Counter
from bulk_mod import base,P,tempfile,subprocess
dag=[]


@lru_cache(None)
def node(cells):
    n=sum(t for t,d,c in cells)
    steps=[]
    if cells:
        for groups,removed,chosen in branches(cells):
            new=tuple((t,h,c)for t,h,c,a in groups)
            if not size(new):continue
            order=[k for t,h,c,a in groups for k in range(a,a+t)]+removed
            assert sorted(order)==list(range(1,n))
            assert len(chosen)==cells[0][1] and min(chosen)>0 and max(chosen)<n
            steps.append([node(new),len(chosen),*chosen,*order])
    dag.append([n,len(steps),*(a for step in steps for a in step)])
    return len(dag)-1


def reduced(order,r,fixed):
    k=len(order)
    order=order+sorted(set(range(23))-set(order))
    assert sorted(order)==list(range(23))
    H=[[((23*(24*(i==j)-1+4*(j in fixed[i]))-r[i]*r[j])//4)%P
        for j in order]for i in order]
    for i in reversed(range(k,23)):
        u=pow(H[i][i],-1,P)
        for j in range(i):
            b=H[j][i]*u%P
            for l in range(i):
                H[j][l]=(H[j][l]-b*H[i][l])%P
    return [H[i][j]for i in range(k)for j in range(k)]


def replay():
    tasks=[]
    for i,(_,r,fixed,d)in enumerate(kept(Counter(),filtered=False)):
        cells,order=prepare(fixed,d)
        tasks.append([i,node(cells),size(cells),*reduced(order,r,fixed)])
    assert len(tasks)==373 and sum(t[2]for t in tasks)==20437876
    data=''.join(' '.join(map(str,row))+'\n' for row in [[len(dag)],*dag,*tasks])
    with tempfile.TemporaryDirectory() as tmp:
        from pathlib import Path
        binary=Path(tmp)/'bulk'
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(base/'bulk_mod.cpp'),'-o',str(binary)],check=True)
        result=subprocess.run([str(binary)],input=data,capture_output=True,text=True,check=True)
        assert [list(map(int,line.split())) for line in result.stdout.splitlines()]==[[i,t[2]]for i,t in enumerate(tasks)]
    print('PASS',len(tasks),len(dag),sum(t[2]for t in tasks))


if __name__=='__main__':replay()

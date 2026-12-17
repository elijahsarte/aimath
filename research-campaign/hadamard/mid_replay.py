"""OpenAI Codex. Replay a contiguous block of profile-18 canonical assignments."""
from mid30 import prepare,groups,size
from rare30 import node,reduced,replay_tasks

def run(start,stop):
    cases=prepare()
    tasks=[]
    setups=[]
    assert 0<=start<stop<=len(cases)
    for r,fixed,d in cases[start:stop]:
        assert all(v%4==3 for v in r)
        cells,order=groups(fixed,d)
        count=size(cells)
        if count:
            setups.append((18,r,order,[(a,b) for a,adj in enumerate(fixed)for b in adj if a<b]))
            tasks.append([len(tasks),node(cells),count,*reduced(order,r,fixed)])
    print('range',start,stop,len(cases),flush=True)
    hits=replay_tasks(tasks,setups,{18:sum(t[2] for t in tasks)})
    if start==0 and stop==len(cases):
        assert sorted(hits)==[0,1,2]
        print("FULL PROFILE 18 PASS")

if __name__=='__main__':
    import sys
    run(*map(int,sys.argv[1:]))

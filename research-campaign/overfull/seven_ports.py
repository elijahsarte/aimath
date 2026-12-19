"""OpenAI Codex. Exhaust arbitrary port multiplicities on seven simple vertices."""
from itertools import combinations,permutations,product
from collections import Counter

def graphs():
    reps=[()]
    for n,total in enumerate((1,2,4,11,34,156,1044),1):
        seen={}
        for base in reps:
            for mask in range(1<<(n-1)):
                g=base+tuple((i,n-1) for i in range(n-1) if mask>>i&1)
                deg=[sum(v in e for e in g) for v in range(n)]
                classes=[[v for v,d in enumerate(deg) if d==a] for a in sorted(set(deg))]
                def code(groups):
                    order=sum(groups,())
                    pos={v:i for i,v in enumerate(order)}
                    return sum(1<<(n*min(pos[x],pos[y])+max(pos[x],pos[y])) for x,y in g)
                key=min(map(code,product(*map(permutations,classes))))
                seen[key]=g
        assert len(seen)==total
        reps=seen.values()
    return reps

def color(g,p,k=5):
    free=[((1<<k)-1) ^ (((1<<x)-1)<<sum(p[:i])) for i,x in enumerate(p)]
    initial=free.copy()
    path=[]
    def go(left):
        if not left:return True
        i,j=min(left,key=lambda e:(free[e[0]]&free[e[1]]).bit_count())
        choices=free[i]&free[j]
        while choices:
            c=choices&-choices
            choices-=c
            free[i]^=c
            free[j]^=c
            path.append((i,j,c))
            if go(left-{(i,j)}):return True
            path.pop()
            free[i]^=c
            free[j]^=c
        return False
    assert go(set(g)),(g,p)
    assert len(path)==len(g) and {(i,j) for i,j,c in path}==set(g)
    for i,j,c in path:
        assert c.bit_count()==1 and initial[i]&initial[j]&c
        initial[i]^=c
        initial[j]^=c

def check(k=5):
    counts=Counter()
    for g in graphs():
        deg=[sum(v in e for e in g) for v in range(7)]
        if len(g)>3*k or max(deg)>k:continue
        constraints=[]
        for n in (2,3,4,5,6):
            for s in combinations(range(7),n):
                cap=k*(n//2)-sum(i in s and j in s for i,j in g)
                if n%2 and cap<0:constraints.append(((),cap))
                if not n%2 and cap<k:constraints.append((s,cap))
        def walk(p,remaining):
            i=len(p)
            if i==7:
                blocked={i for i,m in enumerate(p) if m+deg[i]==k}
                for s,cap in constraints:
                    val=sum(p[j] for j in s)
                    if val>cap:return
                    if val==cap:blocked.update(s)
                if remaining and len(blocked)<7:return
                color(g,p,k)
                counts[sum(p)]+=1
                return
            for v in range(min(remaining,k-deg[i])+1):
                walk(p+(v,),remaining-v)
        walk((),k)
    assert counts=={k:{3:3374,4:31359,5:167270}[k]}
    print(counts)

if __name__=='__main__':
    assert __debug__
    for k in (3,4,5):check(k)

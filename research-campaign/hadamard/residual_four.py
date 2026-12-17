"""Residual variance by vertex type after conditioning the four incident edges."""
from one_four import survivors, star, refine, dual, picks, lcm, Counter

def patterns(kinds, *, energy_window=None):
    # Solve the half-edge equations with within-class edges counted twice.
    N=len(kinds)
    if energy_window is not None:
        mean, lower, upper = energy_window
        weights = [kind[2] for kind in kinds]
        by_weight = sorted(range(N), key=weights.__getitem__)
        costs = [[4*(x+y-mean)**2 for y in weights] for x in weights]

    def gen(i,d,edges,spent):
        if energy_window is not None:
            if spent > upper:
                return
            stubs = [weights[j] for j in by_weight for _ in range(d[j])]
            # Opposite extremes minimize squared sums. Adjacent weights maximize them.
            half = len(stubs)//2
            minimum = 4*sum((a+b-mean)**2 for a,b in zip(stubs[:half], reversed(stubs)))
            if spent + minimum > upper:
                return
            maximum = 4*sum((a+b-mean)**2 for a,b in zip(stubs[::2], stubs[1::2]))
            if spent + maximum < lower:
                return
        if i==N:
            yield edges
            return
        t=kinds[i][0]
        for e in range(min(d[i]//2,t*(t-1)//2)+1):
            caps=[min(d[j],t*kinds[j][0]) for j in range(i+1,N)]
            for v in picks(caps,d[i]-2*e):
                nxt=d[:i]+[0]+[x-y for x,y in zip(d[i+1:],v)]
                adding=[(i,j,z) for j,z in enumerate([e]+v,i) if z]
                new_spent = spent
                if energy_window is not None:
                    new_spent += sum(z*costs[i][j] for i,j,z in adding)
                yield from gen(i+1,nxt,edges+adding,new_spent)
    yield from gen(0,[t*d for t,d,q,u in kinds],[],0)

def test(m,r,ix,dd,qq,s):
    w=lcm(*(v.denominator for v in qq))*(m-4)
    kinds=[(t,d,z,u) for (d,z,u),t in Counter((j,int(v*w),u) for j,v,(i,u) in zip(dd,qq,r) if j).items()]
    t=sum(k*d*z for k,d,z,u in kinds)//(m-4)
    for edges in patterns(kinds):
        g=4*sum(e*(kinds[i][2]+kinds[j][2]-t)**2 for i,j,e in edges)
        if g<s*w*w or g>3*s*w*w:continue
        uedge=sum(e*kinds[i][3]*kinds[j][3] for i,j,e in edges)+r[-1][1]*sum(r[i][1] for i in ix)
        yield uedge
def check():
    count=Counter()
    profiles=set()
    tests=Counter()
    for p,m,h,r,s,q,t in survivors():
        count['variance']+=1
        vs=list(dual(m,r)) if m==h else []
        for ix,qq,dd,b in star(m,r,s,q,t):
            count['star']+=1
            if not refine(qq,dd,b):continue
            count['refined']+=1
            assert h==m
            if not vs:continue
            count['dual']+=1
            profiles.add(p)
            if m<=24:
                assert m in (17,19)
                assert len(vs)==1 and set(vs[0])=={0,1}
                assert all(z==(i!=3) for i,z in r)
                for e in test(m,r,ix,dd,qq,b):
                    tests[m,e]+=1
    print(count,tests)
    assert count == {"star":241, "variance":108, "refined":92, "dual":36}
    print(len(profiles),sorted(profiles))
    assert set(tests)=={(17,1),(19,7),(19,8),(19,9),(19,10)}
    assert {p for p in profiles if sum(i*k for i,k in enumerate(p))<=48}=={
        (10,0,6,6,1),(7,0,11,4,1)}
    assert len(profiles)==16
    assert {sum(i*k for i,k in enumerate(p))//2 for p in profiles}=={
        17,19,25,27,28,29,32,33,34,35}
if __name__=='__main__':check()

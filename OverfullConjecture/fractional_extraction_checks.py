"""R26: exact matching-face extraction and strict weighted-average improvement.
No input coloring; exact rational arithmetic; verification never writes files.
"""
import json
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import lcm
from critical_checks import ROOT, check, degrees
from oddset_checks import counts, matchings
from safe_matching_checks import constraints, optimum
from overfull_checks import overfull_witness


def largest_penalty(n, edges, major, kept):
    """Maximize penalty on the saturated, tight face (not minimize it)."""
    tight=[s for s,t in kept if not t]
    soft=[(s,t) for s,t in kept if t]
    den=lcm(*(t+1 for s,t in soft))
    adj=[[] for _ in range(n)]
    for a,b in edges:
        e=(1<<a)|(1<<b)
        adj[a].append((b,((major&e).bit_count(),sum(s&e==e for s in tight),
                           -sum(den//(t+1) for s,t in soft if s&e==e))))
    @lru_cache(None)
    def dp(free):
        if not free: return (0,0,0),()
        a=(free&-free).bit_length()-1; rem=free^(1<<a)
        best,M=dp(rem)
        for b,w in adj[a]:
            if rem>>b&1:
                sc,C=dp(rem^(1<<b)); sc=tuple(x+y for x,y in zip(sc,w))
                if sc>best: best,M=sc,((a,b),)+C
        return best,M
    score,M=dp((1<<n)-1)
    check(score[:2]==(major.bit_count(),sum(s.bit_count()//2 for s in tight)), 'maximum face mismatch')
    return M,sum((s.bit_count()//2)*(den//(t+1)) for s,t in soft)+score[2],den,dp.cache_info().currsize


def face_data(n, edges, k, major, slack, M):
    em=[(1<<a)|(1<<b) for a,b in M]; used=0
    for e,edge in zip(em,M,strict=True):
        check(edge in edges and not used&e, 'invalid face matching'); used|=e
    check(major&used==major,'face matching misses major vertex')
    X={s:s.bit_count()//2-sum(e&s==e for e in em) for s in slack}
    check(all(x>=0 and (slack[s]>0 or x==0) for s,x in X.items()),'face matching violates tight constraint')
    return used,X


def extraction(n,edges,k,major,slack,M,row):
    """Maximal coefficient <= 1/k, certified by all matching-polytope rows."""
    used,X=face_data(n,edges,k,major,slack,M)
    d=degrees(n,edges); ec=counts(n,edges)
    # Artificial cap min(1/k,1/2) ensures the complementary normalization is positive
    # for every k>0, even when the polytope is a singleton.
    cap=Fraction(1,max(2,k))
    lam=min([cap]+[Fraction(k-d[v],k) for v in range(n) if not used>>v&1]
            +[Fraction(slack[s],k*x) for s,x in X.items() if x])
    check(0<lam<=cap<1,'nonpositive extraction coefficient')
    # Work with integer numerators of (1/k - lam*1_M)/(1-lam).
    a,b=lam.numerator,lam.denominator; den=k*(b-a)
    chosen=set(M); weights=[b-k*a*(e in chosen) for e in edges]
    check(all(0<=w<=den for w in weights),'fractional edge inequality'); row['edge_rows']+=len(edges)
    deg=[0]*n
    for (u,v),w in zip(edges,weights,strict=True): deg[u]+=w; deg[v]+=w
    for v in range(n):
        check(deg[v]<=den and deg[v]>=0,'fractional degree inequality')
        check(deg[v]==b*d[v]-k*a*bool(used>>v&1),'degree numerator identity')
    row['degree_rows']+=n
    for s,t in slack.items():
        h=s.bit_count()//2
        direct=sum(w for (u,v),w in zip(edges,weights,strict=True) if s>>u&1 and s>>v&1)
        check(0<=direct<=h*den,'fractional odd-set inequality')
        check(h*den-direct==b*t-k*a*X[s],'fractional odd slack identity')
        row['odd_rows']+=1
    row['extractions']+=1
    row['full_cap']+=lam==cap
    return lam,X


def fresh(n):
    return dict(n=n,graphs=0,eligible=0,old_guarantee=0,new_guarantee=0,new_only=0,
                equality_cases=0,strictly_above_cases=0,extractions=0,full_cap=0,edge_rows=0,
                degree_rows=0,odd_rows=0,max_dp_states=0,maximum_checks=0,
                safe_minimum=0,unsafe_minimum=0,nonconstant=0,improved_average=0)


def inspect(n,edges,k,row,exhaust=False):
    row['graphs']+=1; row['eligible']+=n<3*k
    major,slack,kept,_=constraints(n,edges,k)
    lo,pen,B,den,_=optimum(n,edges,major,kept)
    hi,maximum,den2,states=largest_penalty(n,edges,major,kept)
    check(den==den2 and k*pen<=B<=k*maximum,'fractional average outside extrema')
    row['max_dp_states']+=states
    lam,X=extraction(n,edges,k,major,slack,hi,row)
    soft=[(s,t) for s,t in kept if t]
    high=sum((Fraction(X[s],t+1) for s,t in soft),Fraction(0))
    check(high==Fraction(maximum,den),'maximum objective replay')
    mean=Fraction(B,k*den)
    improved=(mean-lam*high)/(1-lam)
    check(Fraction(pen,den)<=improved<=mean,'residual fractional expectation outside range')
    row['improved_average']+=improved<mean; row['nonconstant']+=maximum>pen
    # Since the uniform point admits every face matching with positive mass,
    # nonconstant objectives must have their mean strictly between extrema.
    check(maximum==pen or k*pen<B<k*maximum,'relative-interior strictness')
    old=mean<1; new=improved<1
    row['old_guarantee']+=old; row['new_guarantee']+=new; row['new_only']+=new and not old
    row['equality_cases']+=mean==1; row['strictly_above_cases']+=mean>1
    used,Y=face_data(n,edges,k,major,slack,lo)
    safe=all(Y[s]<=t for s,t in slack.items())
    residual=[e for e in edges if e not in lo]
    check(safe==(max(degrees(n,residual),default=0)<k and overfull_witness(n,residual,k-1) is None),'residual safety mismatch')
    check(not new or safe,'strengthened guarantee failed'); row['safe_minimum']+=safe; row['unsafe_minimum']+=not safe
    if exhaust:
        for C in matchings(n,edges):
            used=0; em=[]
            for u,v in C: e=(1<<u)|(1<<v); used|=e; em.append(e)
            if used&major!=major: continue
            Z={s:s.bit_count()//2-sum(s&e==e for e in em) for s,t in kept}
            if any(Z[s] for s,t in kept if not t): continue
            val=sum((Fraction(Z[s],t+1) for s,t in soft),Fraction(0))
            check(Fraction(pen,den)<=val<=high,'exhaustive face optimum mismatch'); row['maximum_checks']+=1
    return dict(old=old,new=new,mean=str(mean),maximum=str(high),lambda_=str(lam),improved=str(improved),maximum_matching=[list(e) for e in hi],minimum_matching=[list(e) for e in lo],safe=safe)


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]; exceptions=[]
    for n in range(2,9):
        row=fresh(n); pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            k=max(degrees(n,edges),default=0)
            if n>=3*k or overfull_witness(n,edges,k) is not None: continue
            result=inspect(n,edges,k,row,n<=7)
            if not result['old']: exceptions.append(dict(n=n,k=k,mask=mask,**result))
        rows.append(row); print('[FRACTIONAL EXTRACTION] '+json.dumps(row),flush=True)
    # Noncolorable boundary and deterministic graph-only larger controls.
    p=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    boundary=fresh(9); bad=inspect(9,sorted(tuple(sorted(e)) for e in p if 9 not in e),3,boundary,True)
    check(not bad['new'] and not bad['safe'],'Petersen boundary must stay unresolved')
    controls=[]; control_exceptions=[]
    # Explicit version-independent integer generator for the deterministic sample.
    state=2601
    def rand(m):
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return (state>>8)%m
    for n in range(9,13):
        row=fresh(n); pairs=list(combinations(range(n),2)); seen=set(); attempts=0
        while row['graphs']<40 and attempts<1000:
            attempts+=1; target=n//3+1; d=[0]*n; edges=[]; order=pairs[:]
            for i in range(len(order)-1,0,-1):
                j=rand(i+1); order[i],order[j]=order[j],order[i]
            for u,v in order:
                if d[u]<target and d[v]<target and rand(10)<8:
                    edges.append((u,v)); d[u]+=1; d[v]+=1
            edges=sorted(edges); key=tuple(edges)
            if key in seen or max(d)!=target or overfull_witness(n,edges,target) is not None: continue
            seen.add(key); result=inspect(n,edges,target,row)
            if not result['old']: control_exceptions.append(dict(n=n,k=target,edges=[list(e) for e in edges],**result))
        check(row['graphs']==40,'insufficient deterministic controls'); controls.append(row)
        print('[FRACTIONAL CONTROL] '+json.dumps(row),flush=True)
    # Three explicit out-of-range controls, including strict improvement above 1
    # and a case for which even the strengthened criterion remains inconclusive.
    base=[e for i,e in enumerate(combinations(range(8),2)) if 127017984>>i&1]
    targeted=[]
    for n,extra,expected in [
        (11,[(8,9),(8,10),(9,10)],True),
        (14,[(8,9),(8,12),(9,10),(9,13),(10,11),(11,12)],True),
        (12,list(combinations(range(8,12),2)),False),
    ]:
        row=fresh(n); edges=sorted(base+extra); result=inspect(n,edges,3,row)
        check(Fraction(result['mean'])>1 and result['new']==expected and result['safe'], 'targeted control mismatch')
        targeted.append(dict(n=n,k=3,edges=[list(e) for e in edges],metrics=row,**result))
    print('[FRACTIONAL TARGETED] '+json.dumps(targeted),flush=True)
    print('[FRACTIONAL BOUNDARY] '+json.dumps(boundary),flush=True)
    print('[FRACTIONAL EXCEPTIONS] '+json.dumps(exceptions),flush=True)
    print('[FRACTIONAL CONTROL EXCEPTIONS] '+json.dumps(control_exceptions),flush=True)
    return dict(orders=rows,exceptions=exceptions,controls=controls,control_exceptions=control_exceptions,targeted=targeted,boundary=boundary,boundary_witness=bad)

if __name__=='__main__': run()

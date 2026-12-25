"""R25: color-independent matching selection with exact odd-set penalties."""
import json
from functools import lru_cache
from itertools import combinations
from math import lcm
from critical_checks import ROOT, check, degrees, checked_coloring
from oddset_checks import counts, matchings
from overfull_checks import verify_coloring, overfull_witness
from block_induction_checks import classify, fresh as block_fresh


def constraints(n, edges, k):
    """Reduce odd constraints by saturation, Lipschitz domination and regular complements."""
    d=degrees(n,edges); major=sum(1<<v for v in range(n) if d[v]==k)
    ec=counts(n,edges); full=(1<<n)-1
    slack={s:k*(s.bit_count()//2)-ec[s] for s in range(1,1<<n) if s.bit_count()%2}
    check(k>0 and max(d,default=0)<=k and min(slack.values(),default=0)>=0,'nonoverfull premise')
    kept=[]; auto=dom=comp=0
    for s,t in sorted(slack.items(),key=lambda x:(x[1],x[0])):
        size=s.bit_count(); h=size//2
        # All saturated vertices inside must use an internal or crossing matching edge.
        lower=max(0,((s&major).bit_count()-(n-size)+1)//2)
        if h-lower<=t:
            auto+=1; continue
        if major==full and n%2==0 and any(a==full^s for a,_ in kept):
            check(slack[full^s]==t,'regular complement slack')
            comp+=1; continue
        if any(t>=u+(s^a).bit_count()//2 for a,u in kept):
            dom+=1; continue
        kept.append((s,t))
    check(len(slack)==len(kept)+auto+dom+comp,'odd constraint partition')
    return major,slack,kept,(auto,dom,comp)


def optimum(n,edges,major,kept):
    """Exact lexicographic maximum: saturated vertices, tight-set edges, soft penalty."""
    tight=[s for s,t in kept if t==0]; soft=[(s,t) for s,t in kept if t]
    den=lcm(*(t+1 for s,t in soft))
    adj=[[] for _ in range(n)]
    for a,b in edges:
        m=(1<<a)|(1<<b)
        w=((m&major).bit_count(),sum(m&s==m for s in tight),sum(den//(t+1) for s,t in soft if m&s==m))
        adj[a].append((b,w))
    @lru_cache(None)
    def dp(free):
        if not free: return (0,0,0),()
        a=(free&-free).bit_length()-1; rem=free^(1<<a)
        best,chosen=dp(rem)
        for b,w in adj[a]:
            if rem>>b&1:
                score,M=dp(rem^(1<<b)); score=tuple(x+y for x,y in zip(score,w))
                if score>best: best,chosen=score,((a,b),)+M
        return best,chosen
    score,M=dp((1<<n)-1)
    target=sum(s.bit_count()//2 for s in tight)
    # Existence of saturation and simultaneous tightness follows from x_e=1/k
    # in the matching polytope. Here verify it by the actual optimizer.
    check(score[:2]==(major.bit_count(),target),'fractional matching face not attained')
    penalty=sum((s.bit_count()//2)* (den//(t+1)) for s,t in soft)-score[2]
    bound=sum(t*(den//(t+1)) for s,t in soft)
    check(penalty>=0,'negative penalty')
    return M,penalty,bound,den,dp.cache_info().currsize


def fresh(n):
    return dict(n=n,graphs=0,eligible_nonoverfull=0,odd_constraints=0,automatic=0,dominated=0,complement=0,tight=0,soft=0,guaranteed=0,optimizer_safe=0,optimizer_unsafe=0,dp_states=0,fallback_matchings=0,fallback_safe=0,no_safe=0,all_safe=0,induction_steps=0,explicit_colorings=0,full_matching_checks=0,dominance_checks=0,independent_optimum_checks=0)


def inspect(n,edges,k,row,exhaust=False):
    major,slack,kept,(auto,dom,comp)=constraints(n,edges,k)
    row['graphs']+=1; row['eligible_nonoverfull']+=n<3*k
    row['odd_constraints']+=len(slack); row['automatic']+=auto; row['dominated']+=dom; row['complement']+=comp
    row['tight']+=sum(t==0 for s,t in kept); row['soft']+=sum(t>0 for s,t in kept)
    M,pen,bound,den,states=optimum(n,edges,major,kept)
    check(k*pen<=bound,'weighted optimum exceeds fractional average')
    guarantee=bound<k*den; row['guaranteed']+=guarantee; row['dp_states']+=states
    tight=[s for s,t in kept if not t]
    soft=[(s,t) for s,t in kept if t]
    def verify(M, direct=False):
        used=0; em=[]
        for a,b in M:
            e=(1<<a)|(1<<b); check((a,b) in edges and not used&e,'invalid matching'); used|=e; em.append(e)
        if used&major!=major: return False
        x={s:s.bit_count()//2-sum(s&e==e for e in em) for s in slack}
        if all(x[s]==0 for s in tight):
            measured=sum(x[s]*(den//(t+1)) for s,t in soft)
            check(measured>=pen,'independent optimizer lower bound violated')
            row['independent_optimum_checks']+=1
        reduced=all(x[s]<=t for s,t in kept)
        full=all(x[s]<=t for s,t in slack.items())
        check(reduced==full,'constraint reduction not equivalent'); row['dominance_checks']+=1
        if direct:
            residual=[e for e in edges if e not in M]
            check(full==(max(degrees(n,residual),default=0)<k and overfull_witness(n,residual,k-1) is None),'independent residual check')
        return full
    actual=sum((s.bit_count()//2-sum(s&((1<<a)|(1<<b))==((1<<a)|(1<<b)) for a,b in M))*(den//(t+1)) for s,t in soft)
    check(actual==pen,'optimizer reported penalty differs from matching')
    safe=verify(M,True); check(not guarantee or safe,'weighted guarantee failed')
    row['optimizer_safe']+=safe; row['optimizer_unsafe']+=not safe
    chosen=M if safe else None
    if exhaust or not safe:
        for C in matchings(n,edges):
            if exhaust: row['full_matching_checks']+=1
            if not safe: row['fallback_matchings']+=1
            ok=verify(C)
            if ok and chosen is None: chosen=C
            if ok and not exhaust: break
        if not safe and chosen is not None: row['fallback_safe']+=1
    if chosen is None:
        row['no_safe']+=1; return dict(guaranteed=bool(guarantee),penalty=pen,average_numerator=bound,denominator=den,matching=[list(e) for e in M])
    check(verify(chosen,True),'chosen matching unsafe'); row['all_safe']+=1
    _,_,step=classify(n,edges,k,chosen,block_fresh(n)); row['induction_steps']+=step
    # Only now call a coloring search on the residual, not on the input graph.
    residual=[e for e in edges if e not in chosen]
    col=checked_coloring(n,residual,k-1)
    if col is not None:
        a=dict(zip(residual,col)); a.update({e:k-1 for e in chosen})
        check(verify_coloring(n,edges,k,[a[e] for e in edges]),'matching extension invalid'); row['explicit_colorings']+=1
    return dict(guaranteed=bool(guarantee),penalty=pen,average_numerator=bound,denominator=den,matching=[list(e) for e in M])


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]; exceptions=[]
    for n in range(2,9):
        row=fresh(n); pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]
            k=max(degrees(n,edges),default=0)
            if n>=3*k or any(e>k*(s.bit_count()//2) for s,e in enumerate(counts(n,edges)) if s.bit_count()%2): continue
            result=inspect(n,edges,k,row,n<=7)
            if not result['guaranteed']: exceptions.append(dict(n=n,k=k,mask=mask,**result))
        rows.append(row); print('[WEIGHTED MATCHING] '+json.dumps(row),flush=True)
    p=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    boundary=fresh(9); inspect(9,sorted(tuple(sorted(e)) for e in p if 9 not in e),3,boundary,True)
    check(boundary['no_safe']==1 and boundary['guaranteed']==0,'Petersen boundary')
    print('[WEIGHTED BOUNDARY] '+json.dumps(boundary),flush=True)
    print('[WEIGHTED EXCEPTIONS] '+json.dumps(exceptions),flush=True)
    return rows,boundary,exceptions

if __name__=='__main__': run()

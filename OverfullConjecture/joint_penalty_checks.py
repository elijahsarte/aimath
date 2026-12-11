"""R28: joint penalty bounds for bad matchings, exact integer certificates.
No input edge coloring, no floating-point arithmetic, no writes in replay.
"""
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm
from critical_checks import ROOT, check, degrees
from oddset_checks import matchings
from overfull_checks import overfull_witness
from safe_matching_checks import constraints, optimum
from residual_witness_checks import structural
from fractional_extraction_checks import face_data


def conditional_optimum(n, edges, major, tight, soft, den, S, t):
    """Maximize weighted internal edges on face subject to X(S)>t.
    DP state free vertices and remaining permitted internal edges of S.
    Lexicographic saturation and tightness enforce the full face.
    """
    cap=S.bit_count()//2-t-1
    check(cap>=0,'impossible retained soft row')
    adj=[[] for _ in range(n)]
    for u,v in edges:
        e=(1<<u)|(1<<v)
        adj[u].append((v,int(e&S==e),((e&major).bit_count(),
                    sum(e&T==e for T in tight),
                    sum(den//(a+1) for T,a in soft if e&T==e))))
    @lru_cache(None)
    def dp(free, budget):
        if not free: return (0,0,0),()
        u=(free&-free).bit_length()-1; rem=free^(1<<u)
        best,M=dp(rem,budget)
        for v,c,w in adj[u]:
            if rem>>v&1 and c<=budget:
                score,C=dp(rem^(1<<v),budget-c)
                score=tuple(a+b for a,b in zip(score,w))
                if score>best: best,M=score,((u,v),)+C
        return best,M
    score,M=dp((1<<n)-1,cap)
    states=dp.cache_info().currsize
    target=(major.bit_count(),sum(T.bit_count()//2 for T in tight))
    if score[:2]!=target: return None,None,states
    constant=sum((T.bit_count()//2)*(den//(a+1)) for T,a in soft)
    return constant-score[2],M,states


def inspect(n, edges, k, row, exhaust=False, explicit=()):
    major,slack,old,_=constraints(n,edges,k)
    _,kept,_,_=structural(n,edges,k,major,slack)
    new=sorted(set([(s,t) for s,t in old if not t]+kept),key=lambda z:(z[1],z[0]))
    tight=[s for s,t in new if not t]; soft=[(s,t) for s,t in new if t]
    den=lcm(*(t+1 for s,t in soft)); bound=sum(t*(den//(t+1)) for s,t in soft)
    row['graphs']+=1; row['soft']+=len(soft)
    row['old_guarantee']+=bound<k*den
    # A violated S forces X(T)>=max(0,t(S)+1-|S triangle T|/2).
    # This is a graph-only, joint lower bound on the whole penalty.
    low={S:sum(max(0,t+1-(S^T).bit_count()//2)*(den//(a+1)) for T,a in soft) for S,t in soft}
    analytic=min(low.values(),default=den)
    check(analytic>=den,'joint lower bound below individual bound')
    row['joint_pairs']+=len(soft)**2
    row['analytic_stronger']+=analytic>den
    row['analytic_guarantee']+=bound<k*analytic
    # Exact per-row conditioned optimization; independently verify its witnesses.
    exact={}; witnesses=[]
    for S,t in soft:
        p,M,states=conditional_optimum(n,edges,major,tight,soft,den,S,t)
        row['conditional_queries']+=1; row['conditional_states']+=states
        exact[S]=p
        if p is None:
            row['impossible_rows']+=1; continue
        row['feasible_rows']+=1
        _,X=face_data(n,edges,k,major,slack,M)
        check(X[S]>t,'conditional matching does not violate row')
        check(p==sum(X[T]*(den//(a+1)) for T,a in soft) and p>=low[S],'conditional bound or witness invalid')
        witnesses.append(M)
    possible=[p for p in exact.values() if p is not None]
    threshold=min(possible,default=None)
    row['all_face_safe']+=threshold is None
    row['exact_stronger']+=threshold is not None and threshold>analytic
    guaranteed=threshold is None or bound<k*threshold
    row['exact_guarantee']+=guaranteed
    row['new_only']+=guaranteed and bound>=k*den
    M,p,_,_,_=optimum(n,edges,major,new)
    best=overfull_witness(n,[e for e in edges if e not in M],k-1) is None
    row['selected_safe']+=best
    check(not guaranteed or best,'joint sufficient criterion contradicted')
    observed={S:None for S,t in soft}
    def validate(C):
        used=0; em=[]
        for u,v in C:
            e=(1<<u)|(1<<v); check((u,v) in edges and not e&used,'invalid matching'); used|=e; em.append(e)
        row['matching_checks']+=1
        if used&major!=major: return
        X={s:s.bit_count()//2-sum(e&s==e for e in em) for s in slack}
        if any(X[s] for s,t in slack.items() if t==0): return
        row['face_checks']+=1
        P=sum(X[T]*(den//(a+1)) for T,a in soft)
        violations=[S for S,t in soft if X[S]>t]
        check(bool(violations)==any(X[s]>t for s,t in slack.items()),'reduced row failure equivalence')
        if violations:
            row['bad_face_checks']+=1
            check(threshold is not None and P>=threshold>=analytic,'bad matching contradicts joint threshold')
        for S in violations:
            check(exact[S] is not None and P>=exact[S]>=low[S],'row conditional lower bound violated')
            observed[S]=P if observed[S] is None else min(P,observed[S])
        for S,t in soft:
            for T,a in soft:
                check(abs(X[S]-X[T])<=(S^T).bit_count()//2,'joint Lipschitz')
    for C in [M,*witnesses,*explicit]: validate(C)
    if exhaust:
        for C in matchings(n,edges): validate(C)
        check(observed==exact,'independent conditional optimum mismatch')
        row['exhaustive_graphs']+=1; row['independent_rows']+=len(soft)
    return dict(mean=str(Fraction(bound,k*den)),analytic=str(Fraction(analytic,den)),
                exact=None if threshold is None else str(Fraction(threshold,den)),
                guarantee=guaranteed,safe=best,soft=len(soft))


def fresh(n):
    return dict(n=n,graphs=0,soft=0,old_guarantee=0,joint_pairs=0,analytic_stronger=0,
                analytic_guarantee=0,conditional_queries=0,conditional_states=0,impossible_rows=0,
                feasible_rows=0,all_face_safe=0,exact_stronger=0,exact_guarantee=0,new_only=0,
                selected_safe=0,matching_checks=0,face_checks=0,bad_face_checks=0,
                exhaustive_graphs=0,independent_rows=0)


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]; examples=[]
    for n in range(2,9):
        row=fresh(n); pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            edges=[e for i,e in enumerate(pairs) if mask>>i&1]; k=max(degrees(n,edges),default=0)
            if n>=3*k or overfull_witness(n,edges,k) is not None: continue
            result=inspect(n,edges,k,row,n<=7)
            if len(examples)<8 and Fraction(result['analytic'])>1:
                examples.append(dict(n=n,k=k,mask=mask,**result))
        rows.append(row); print('[JOINT PENALTY] '+json.dumps(row),flush=True)
    # Preserve the actual boundary, and use the existing R26/R27 controls.
    p=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    boundary=fresh(9); b=inspect(9,sorted(tuple(sorted(e)) for e in p if 9 not in e),3,boundary,True)
    check(not b['safe'] and not b['guarantee'],'Petersen boundary')
    controls=[]
    for src in json.loads((ROOT/'results/R26.json').read_text())['targeted']:
        n,k=src['n'],src['k']; edges=[tuple(e) for e in src['edges']]; row=fresh(n)
        res=inspect(n,edges,k,row,True); controls.append(dict(kind='R26',metrics=row,witness=res))
    for src in json.loads((ROOT/'results/R27.json').read_text())['controls']:
        edges=[tuple(e) for e in src['edges']]; n=src['metrics']['n']; k=max(degrees(n,edges)); row=fresh(n)
        res=inspect(n,edges,k,row,True); controls.append(dict(kind=src['kind'],metrics=row,witness=res))
    # Double two seven-vertex atlas representatives to force mean=1.
    # The graph-only joint threshold exceeds 1 in both, including a control
    # where no soft row can be violated on the face at all.
    for mask in (428145,301779):
        E=[e for i,e in enumerate(combinations(range(7),2)) if mask>>i&1]
        k=max(degrees(7,E)); edges=E+[(u+7,v+7) for u,v in E]; row=fresh(14)
        res=inspect(14,edges,k,row,True)
        check(res['mean']=='1' and Fraction(res['analytic'])>1 and res['guarantee'] and res['safe'],'joint-only control')
        controls.append(dict(kind='double',mask=mask,k=k,edges=[list(e) for e in edges],metrics=row,witness=res))
    print('[JOINT CONTROLS] '+json.dumps(controls),flush=True)
    print('[JOINT BOUNDARY] '+json.dumps(dict(metrics=boundary,witness=b)),flush=True)
    print('[JOINT EXAMPLES] '+json.dumps(examples),flush=True)
    return dict(orders=rows,boundary=boundary,boundary_witness=b,controls=controls,examples=examples)

if __name__=='__main__': run()

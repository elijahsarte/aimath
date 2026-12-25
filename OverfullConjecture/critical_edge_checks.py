"""R30: degree-sensitive critical-edge pruning and combined induction penalty.
Standard library only; no certificate writes; external VAL/polytope premises.
"""
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm
from critical_checks import ROOT, check, degrees, checked_coloring
from oddset_checks import matchings, counts
from strip_checks import (critical_support_prune, make_core, normalize_core,
                          nonoverfull, obstruction)
from safe_matching_checks import constraints
from residual_witness_checks import structural
from overfull_checks import verify_coloring


def adjacency(n,E):
    a=[set() for _ in range(n)]
    for u,v in E: a[u].add(v); a[v].add(u)
    return a


def edge(u,v): return (min(u,v),max(u,v))


def forced_closure(n,E,k,seed):
    """Necessary closure of a hypothetical k-critical subgraph containing seed.
    E already has degree <= k. Each major vertex forces its entire available star.
    """
    a=adjacency(n,E); d=list(map(len,a)); P={v for v in range(n) if d[v]==k}
    F={seed}; rounds=0
    while True:
        rounds+=1; new=set(F); low=[0]*n
        used={v for e in F for v in e}
        for v in used: low[v]=2
        for x,y in F:
            for u,v in ((x,y),(y,x)):
                candidates=(a[u]&P)-{v}
                need=k-d[v]+1
                if len(candidates)<need: return None,rounds
                low[v]=max(low[v],k+1-len(candidates))
                if len(candidates)==need:
                    for z in candidates: new.update(edge(z,w) for w in a[z])
        for v in used:
            majors=a[v]&P
            if len(majors)<2 or low[v]>d[v]: return None,rounds
            if len(majors)==2:
                for z in majors: new.update(edge(z,w) for w in a[z])
            if low[v]==d[v]: new.update(edge(v,w) for w in a[v])
        if new==F: return F,rounds
        F=new


def forced_overfull_conflict(n,F,k):
    # A proper edge subset of a deletion-critical graph cannot be overfull.
    # If F itself has >1 excess, deleting an internal edge still witnesses it.
    for s,c in enumerate(counts(n,F)):
        excess=c-k*(s.bit_count()//2)
        if excess>0 and (c<len(F) or excess>1): return True
    return False


def edge_prune(n,E,k,closure=True):
    """Delete impossible edges simultaneously. Each pass preserves every critical core."""
    E=set(E); stats=dict(passes=0,local_deleted=0,closure_deleted=0,closure_queries=0,closure_rounds=0,forced_extra=0)
    while E:
        a=adjacency(n,E); d=list(map(len,a)); P={v for v in range(n) if d[v]==k}
        bad=set()
        for u,v in E:
            if min(len(a[u]&P),len(a[v]&P))<2 or any(len((a[x]&P)-{y})<k-d[y]+1 for x,y in ((u,v),(v,u))): bad.add((u,v))
        if bad:
            E-=bad; stats['local_deleted']+=len(bad); stats['passes']+=1; continue
        if not closure: break
        for e in sorted(E):
            F,r=forced_closure(n,E,k,e); stats['closure_queries']+=1; stats['closure_rounds']+=r
            if F is None or forced_overfull_conflict(n,F,k): bad.add(e)
            else: stats['forced_extra']+=len(F)-1
        if not bad: break
        E-=bad; stats['closure_deleted']+=len(bad); stats['passes']+=1
    return tuple(sorted(E)),stats


def prune_run(atlas):
    rows=[]; examples=[]
    for n in range(2,9):
        row=dict(n=n,graphs=0,old_empty=0,local_empty=0,new_empty=0,local_improved=0,closure_improved=0,critical_preserved=0,colorability_checks=0,passes=0,local_deleted=0,closure_deleted=0,closure_queries=0,closure_rounds=0,forced_extra=0)
        pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            E=tuple(e for i,e in enumerate(pairs) if mask>>i&1); k=max(degrees(n,E),default=0)
            if k<2: continue
            row['graphs']+=1
            active,_=critical_support_prune(n,E,k); old={e for e in E if set(e)<=active}
            local,_=edge_prune(n,E,k,False); new,stats=edge_prune(n,E,k)
            check(set(new)<=set(local)<=old,'pruning hierarchy')
            row['old_empty']+=not old; row['local_empty']+=not local; row['new_empty']+=not new
            row['local_improved']+=len(local)<len(old); row['closure_improved']+=len(new)<len(local)
            for key,val in stats.items(): row[key]+=val
            c=checked_coloring(n,E,k); c2=checked_coloring(n,new,k)
            check((c is None)==(c2 is None),'critical pruning changed colorability'); row['colorability_checks']+=1
            if c is None:
                C=E
                for e in E:
                    T=tuple(f for f in C if f!=e)
                    if checked_coloring(n,T,k) is None: C=T
                check(set(C)<=set(new),'deletion-critical core lost'); row['critical_preserved']+=1
                # Verify forced closure for each actual critical edge, using the
                # independent deletion-critical witness as a ground truth.
                for e in C:
                    F,_=forced_closure(n,new,k,e)
                    check(F is not None and F<=set(C) and not forced_overfull_conflict(n,F,k),'forced closure not necessary')
            if len(new)<len(local) and len(examples)<6:
                examples.append(dict(n=n,k=k,mask=mask,old=len(old),local=len(local),new=len(new)))
        rows.append(row); print('[EDGE PRUNING] '+json.dumps(row),flush=True)
    return rows,examples


def candidate_cores(n,G,patterns):
    """Independently enumerate every catalog core obtainable after matching deletion.
    For a safe residual, an occurrence must be induced on its vertex set.
    """
    result=set()
    for b in (9,11):
        h=b//2
        for S0 in combinations(range(n),b):
            S=set(S0); es=tuple(e for e in G if set(e)<=S); q=len(es)-3*h
            if not 0<=q<=h: continue
            idx={v:i for i,v in enumerate(S0)}
            for extra in combinations(es,q):
                if len({v for e in extra for v in e})!=2*q: continue
                F=tuple(e for e in es if e not in extra)
                key=normalize_core(b,tuple((idx[u],idx[v]) for u,v in F))
                if key is not None and key in patterns[b]: result.add(F)
    return sorted(result)


def combined_optimum(n,G,major,tight,soft,cores):
    """Minimize P=sum X/(t+1)+sum(1-|M intersect F|/h_F) on the tight face."""
    hs=[len(F)//3 for F in cores]
    den=lcm(*[t+1 for s,t in soft],*hs)
    adj=[[] for _ in range(n)]
    Fs=list(map(set,cores))
    for u,v in G:
        e=(u,v); m=(1<<u)|(1<<v)
        w=((m&major).bit_count(),sum(m&s==m for s in tight),sum(den//(t+1) for s,t in soft if m&s==m)+sum(den//h for F,h in zip(Fs,hs) if e in F))
        adj[u].append((v,w))
    @lru_cache(None)
    def dp(free):
        if not free: return (0,0,0),()
        u=(free&-free).bit_length()-1; rem=free^(1<<u); best,M=dp(rem)
        for v,w in adj[u]:
            if rem>>v&1:
                s,N=dp(rem^(1<<v)); s=tuple(a+b for a,b in zip(s,w))
                if s>best: best,M=s,((u,v),)+N
        return best,M
    score,M=dp((1<<n)-1)
    check(score[:2]==(major.bit_count(),sum(s.bit_count()//2 for s in tight)),'combined face not attained')
    constant=sum((s.bit_count()//2)*(den//(t+1)) for s,t in soft)+den*len(cores)
    return M,Fraction(constant-score[2],den),dp.cache_info().currsize


def inspect_strip(n,G,patterns,row):
    k=4; major,slack,old,_=constraints(n,G,k)
    _,keep,_,_=structural(n,G,k,major,slack)
    tight=[s for s,t in slack.items() if t==0]
    soft=[(s,t) for s,t in keep if t>0]
    cores=candidate_cores(n,G,patterns); Fs=list(map(set,cores)); hs=[len(F)//3 for F in cores]
    mu=sum((Fraction(t,k*(t+1)) for s,t in soft),Fraction(0))+Fraction(len(cores),k)
    M,val,states=combined_optimum(n,G,major,tight,soft,cores)
    row['graphs']+=1; row['cores']+=len(cores); row['max_cores']=max(row['max_cores'],len(cores)); row['dp_states']+=states
    row['guaranteed']+=mu<1; row['optimum_lt_one']+=val<1
    check(val<=mu,'combined fractional mean bound')
    relevant=[(s,s.bit_count()//2-t) for s,t in slack.items() if s.bit_count()//2>t]
    # Direct enumeration independently verifies the optimum, the no-core
    # criterion and the penalty lower bound for each bad face matching.
    low=None; good=None; observed=set(); selected_good=False
    for N in matchings(n,G):
        row['matchings']+=1
        covered=sum(1<<v for e in N for v in e)
        if covered&major!=major: continue
        masks=[(1<<u)|(1<<v) for u,v in N]
        def count(s): return sum(m&s==m for m in masks)
        if any(count(s)<s.bit_count()//2 for s in tight): continue
        row['face']+=1
        S=set(N); missed=[i for i,F in enumerate(Fs) if not S&F]
        pen=sum((Fraction(s.bit_count()//2-count(s),t+1) for s,t in soft),Fraction(0))+sum((1-Fraction(len(S&F),h) for F,h in zip(Fs,hs)),Fraction(0))
        if low is None or pen<low: low=pen
        safe=all(count(s)>=r for s,r in relevant)
        if safe:
            H=tuple(e for e in G if e not in S)
            # Catalog lookup independently checks existence of a core in H.
            blocked=obstruction(n,H,patterns) is not None
            check(blocked==bool(missed),'independent core occurrence mismatch')
            observed.update(missed); row['safe']+=1; row['core_blocked']+=blocked
            if not blocked:
                row['good']+=1
                if good is None: good=N
                if S==set(M): selected_good=True
        else: blocked=False
        if not safe or blocked:
            check(pen>=1,'bad face matching has penalty below one')
    check(low==val,'combined DP optimum mismatch')
    check(not (val<1) or selected_good,'combined penalty selection failed')
    check(good is not None,'targeted strip graph has no good matching')
    row['selected_good']+=selected_good; row['reachable_cores']+=len(observed)
    W=M if selected_good else good
    H=tuple(e for e in G if e not in W); c=checked_coloring(n,H,3)
    check(c is not None,'core-free residual not 3-colorable')
    colors=dict(zip(H,c)); colors.update({e:3 for e in W})
    check(verify_coloring(n,G,4,[colors[e] for e in G]),'combined explicit coloring invalid'); row['extensions']+=1


def strip_run():
    # Catalog is independently regenerated by R29 before this stage. Here
    # replay the frozen canonical patterns and cross-check every occurrence.
    cat=json.loads((ROOT/'results/R29.json').read_text(encoding='utf-8'))['catalog']
    patterns={a['n']:tuple(tuple(map(tuple,p['direct'])) for p in a['patterns']) for a in cat}
    rows=[]
    for b,keys in patterns.items():
        for ix,key in enumerate(keys):
            C=make_core(b,key); d=degrees(b,C)
            for n in range(b,12):
                extra=[e for e in combinations(range(n),2) if e not in C]
                for q in (1,2):
                    row=dict(n=n,base_order=b,pattern=ix,added=q,graphs=0,cores=0,max_cores=0,reachable_cores=0,guaranteed=0,optimum_lt_one=0,selected_good=0,dp_states=0,matchings=0,face=0,safe=0,core_blocked=0,good=0,extensions=0)
                    # Exhaust all one-edge controls. Deterministic first 12
                    # admissible two-edge controls per base and order.
                    for X in combinations(extra,q):
                        G=tuple(sorted(C+X))
                        if max(degrees(n,G))!=4 or not nonoverfull(n,G,4): continue
                        inspect_strip(n,G,patterns,row)
                        if q==2 and row['graphs']==12: break
                    rows.append(row); print('[COMBINED STRIP] '+json.dumps(row),flush=True)
    return rows


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows,examples=prune_run(atlas)
    return dict(pruning=rows,examples=examples,strip=strip_run())

if __name__=='__main__': run()

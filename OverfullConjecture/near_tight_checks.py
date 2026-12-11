"""R37: exact two-star extension of balanced odd exteriors; read-only."""
import json
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from balanced_completion_checks import balance, component_edges
from tight_block_packing_checks import saturation
from overfull_checks import verify_coloring
from strip_checks import make_core


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible pairs tight near_one near_two exterior_colorable exterior_noncolorable balanced_colorings swaps potential_drop exact_queries brute_queries fixed_success fixed_failure repaired unresolved lifts loss_above_k above_k_lifts graph_guarantee_raw graph_guarantee_matching graph_guarantee_density triple_supports bad_supports no_perfect_matching no_safe_matching matching_checks density_rows kempe_trials structural_queries structural_guarantee unbalanced_trials unbalanced_repaired'.split(),0))


def repeated_choices(ports, support):
    ids=[i for i,(w,c) in enumerate(ports) if w in support]
    yield ()
    for i in ids: yield (i,)
    for i,j in combinations(ids,2):
        if ports[i][0]!=ports[j][0] and ports[i][1]!=ports[j][1]: yield (i,j)


def repeated_extension(k,ports,adjacent,unique,supports):
    """Each repeated color gets a matching of size 0,1,2; unique colors local."""
    p=[0]*len(unique)
    for w,c in ports:p[w]+=1
    q=[max(0,a-b) for a,b in zip(p,unique,strict=True)]
    def rec(j,used,assigned,savings):
        if j==len(supports):
            if any(assigned[w]<q[w] for w in range(len(q))):return None
            if adjacent and len(ports)-savings>=k:return None
            return []
        for ids in repeated_choices(ports,supports[j]):
            if any(i in used for i in ids):continue
            a=assigned.copy()
            for i in ids:a[ports[i][0]]+=1
            out=rec(j+1,used.union(ids),a,savings+max(0,len(ids)-1))
            if out is not None:return [ids]+out
        return None
    return rec(0,set(),[0]*len(q),0)


def missing_sets(m,k,es,col):
    miss=[set(range(k)) for _ in range(m)]
    for (u,v),c in zip(es,col,strict=True):miss[u].remove(c);miss[v].remove(c)
    return miss


def extend(m,k,es,col,ports,adjacent):
    miss=missing_sets(m,k,es,col);sup=[{w for w in range(m) if c in miss[w]} for c in range(k)]
    repeated=[c for c in range(k) if len(sup[c])>1]
    unique=[sorted(c for c in s if len(sup[c])==1) for s in miss]
    choice=repeated_extension(k,ports,adjacent,list(map(len,unique)),[sup[c] for c in repeated])
    if choice is None:return None
    out=[-1]*len(ports)
    for c,ids in zip(repeated,choice,strict=True):
        for i in ids:out[i]=c
    for i,(w,v) in enumerate(ports):
        if out[i]<0:out[i]=unique[w].pop(0)
    edges=list(es)+[(w,m+v) for w,v in ports];colors=list(col)+out
    if adjacent:edges.append((m,m+1));colors.append(min(set(range(k))-set(out)))
    check(verify_coloring(m+2,edges,k,colors),'R37 explicit exterior extension')
    return colors


def brute(k,miss,ports,adjacent):
    """Independent edge-by-edge list coloring, no repeated-color decomposition."""
    left=[set(s) for s in miss];center=[set(),set()]
    order=sorted(ports,key=lambda e:(len(left[e[0]]),e))
    def rec(i):
        if i==len(order):return not adjacent or len(center[0]|center[1])<k
        w,v=order[i]
        for c in sorted(left[w]-center[v]):
            left[w].remove(c);center[v].add(c)
            ok=rec(i+1)
            left[w].add(c);center[v].remove(c)
            if ok:return True
        return False
    return rec(0)


def perfect_matchings(es,remaining):
    if not remaining:
        yield ();return
    u=min(remaining)
    for i,(a,b) in enumerate(es):
        if a==u and b in remaining or b==u and a in remaining:
            v=b if a==u else a
            for rest in perfect_matchings(es,remaining-{u,v}):yield (i,)+rest


def triple_guarantees(m,k,es,ports,adjacent,r):
    """Filter bad hypothetical triple supports without computing a coloring."""
    a=[k-d for d in degrees(m,es)];ec=counts(m,es)
    raw=pm=den=True
    for B in combinations([w for w in range(m) if a[w]],3):
        r['triple_supports']+=1;S=set(B);unique=[x-int(w in S) for w,x in enumerate(a)]
        if repeated_extension(k,ports,adjacent,unique,[S]) is not None:continue
        raw=False;r['bad_supports']+=1;found=False;safe=False
        for ids in perfect_matchings(es,set(range(m))-S):
            found=True;r['matching_checks']+=1
            masks=[(1<<es[i][0])|(1<<es[i][1]) for i in ids]
            valid=True
            for U in range(1,1<<m):
                if U.bit_count()%2==0:continue
                r['density_rows']+=1
                if ec[U]-sum(U&e==e for e in masks)>(k-1)*(U.bit_count()//2):valid=False
            if valid:safe=True;break
        if not found:r['no_perfect_matching']+=1
        else:pm=False
        if not safe:r['no_safe_matching']+=1
        else:den=False
    check(not raw or pm,'Raw implies matching guarantee');check(not pm or den,'Matching implies density guarantee')
    return raw,pm,den


def repair(m,k,es,col,ports,adjacent,r,balanced=True):
    for a,b in combinations(range(k),2):
        pending={i for i,c in enumerate(col) if c in (a,b)}
        while pending:
            ids,_=component_edges(es,pending,es[min(pending)][0]);pending-=ids
            c=list(col)
            for i in ids:c[i]=b if c[i]==a else a
            sizes=[c.count(z) for z in range(k)]
            if (max(sizes)-min(sizes)<=1)!=balanced:continue
            r['kempe_trials' if balanced else 'unbalanced_trials']+=1
            check(verify_coloring(m,es,k,c),'Kempe coloring')
            out=extend(m,k,es,c,ports,adjacent)
            if not balanced:
                check((out is not None)==brute(k,missing_sets(m,k,es,c),ports,adjacent),'Unbalanced independent extension')
            if out is not None:return out
    return None


def inspect(n,es,k,r,only_pair=None,expect=True):
    r['graphs']+=1
    if n%2==0 or not k:return
    ec=counts(n,es);d=degrees(n,es)
    if any(e>k*(S.bit_count()//2) for S,e in enumerate(ec)):return
    r['nonoverfull']+=1;r['eligible']+=int(n<3*k)
    t=k*(n//2)-len(es);m=n-2
    for u,v in combinations(range(n),2):
        if only_pair is not None and (u,v)!=only_pair:continue
        r['pairs']+=1;S=((1<<n)-1)^(1<<u)^(1<<v);s=k*(m//2)-ec[S]
        if s>min(2,k):continue
        r[{0:'tight',1:'near_one',2:'near_two'}[s]]+=1
        old=[w for w in range(n) if w not in (u,v)];lab={w:i for i,w in enumerate(old)};lab[u]=m;lab[v]=m+1
        F=[];ports=[];adjacent=False
        for a,b in es:
            x,y=sorted((lab[a],lab[b]))
            if y<m:F.append((x,y))
            elif x<m:ports.append((x,y-m))
            else:adjacent=True
        P=len(ports);L=P+int(adjacent)
        check(L==k-t+s,'Pair loss identity')
        r['loss_above_k']+=int(L>k)
        if s==1:
            raw,pm,den=triple_guarantees(m,k,F,ports,adjacent,r)
            r['graph_guarantee_raw']+=raw;r['graph_guarantee_matching']+=pm;r['graph_guarantee_density']+=den
            # In this regime only forced repeated-color uses matter. A raw
            # universal guarantee is exactly a matching of all full-degree ports.
            if (not adjacent or L<=k) and sum(x<k for x in degrees(m,F))>=3:
                forced={lab[w] for w in old if d[w]==k and any(x==lab[w] for x,c in ports)}
                structural=any({ports[i][0] for i in ids}>=forced for ids in repeated_choices(ports,forced))
                check(raw==structural,'Structural one-triple raw equivalence')
                r['structural_queries']+=1;r['structural_guarantee']+=structural
        else:den=False
        c=checked_coloring(m,F,k)
        if c is None:r['exterior_noncolorable']+=1;continue
        r['exterior_colorable']+=1;c,miss,ms=balance(m,F,k,c,r)
        check(ms.count(3)==s and ms.count(1)==k-s,'Balanced odd near-tight missing counts')
        out=extend(m,k,F,c,ports,adjacent);r['exact_queries']+=1
        check((out is not None)==brute(k,miss,ports,adjacent),'Independent fixed-color extension');r['brute_queries']+=1
        if out is not None:r['fixed_success']+=1
        else:
            r['fixed_failure']+=1
            check(s>0 and not den,'Guaranteed extension failed')
            out=repair(m,k,F,c,ports,adjacent,r)
            r['repaired']+=int(out is not None)
            if out is None and s>=2:
                out=repair(m,k,F,c,ports,adjacent,r,balanced=False)
                r['unbalanced_repaired']+=int(out is not None)
            r['unresolved']+=int(out is None)
        if out is not None:
            check(expect,'Negative control extended')
            r['lifts']+=1;r['above_k_lifts']+=int(L>k)
    return r


def critical_parity(n,es,k):
    """Odd nonoverfull deletion-critical graphs with <=3 deficient vertices."""
    d=degrees(n,es);a=[k-x for x in d];D=sum(a);t=(D-k)//2;R={v for v,x in enumerate(a) if x}
    check(n%2==1 and all(d) and D>=k and len(R)==3 and all(a[v]>=t+1 for v in R),'Critical profile')
    check(checked_coloring(n,es,k) is None,'Critical negative control')
    r=dict(n=n,k=k,deficiency=D,slack=t,edges=len(es),deletions=0,deficient_edges=0,incident_edges=0,triple_colors=0,intersection_checks=0)
    for i,(u,v) in enumerate(es):
        F=es[:i]+es[i+1:];c=checked_coloring(n,F,k);check(c is not None,'Deletion critical')
        miss=missing_sets(n,k,F,c);ms=[sum(z in s for s in miss) for z in range(k)]
        check(not miss[u]&miss[v] and all(x%2 for x in ms),'Critical endpoint parity')
        r['deletions']+=1
        check(not(u in R and v in R),'Deficient triple independent')
        if u in R or v in R:
            x=u if u in R else v;y,z=sorted(R-{x});T={c for c in range(k) if ms[c]==3}
            check(max(ms)<=3 and len(T)==t+1 and T==miss[y]&miss[z],'Exact triple-color intersection')
            check(all((c in miss[u])!=(c in miss[v]) for c in T),'Triple at one endpoint')
            r['incident_edges']+=1;r['triple_colors']+=len(T);r['intersection_checks']+=1
    return r


def abstract_profiles():
    """Independent exhaustive list controls: arbitrary unique/repeated incidences."""
    r=dict(profiles=0,queries=0,feasible=0,infeasible=0)
    # Three exterior vertices, k=3, exactly one repeated color (0), other two unique.
    for owners in product(range(3),repeat=2):
        miss=[{0} for _ in range(3)]
        for c,w in enumerate(owners,1):miss[w].add(c)
        for mask in range(64):
            ports=[(w,v) for w in range(3) for v in range(2) if mask>>(2*w+v)&1]
            if any(sum(w==x for x,v in ports)>len(miss[w]) for w in range(3)):continue
            for adj in (False,True):
                if any(sum(v==z for w,z in ports)+adj>3 for v in range(2)):continue
                r['queries']+=1;out=repeated_extension(3,ports,adj,[len(s)-1 for s in miss],[set(range(3))]) is not None
                check(out==brute(3,miss,ports,adj),'Abstract one-triple list extension');r['feasible' if out else 'infeasible']+=1
        r['profiles']+=1
    return r


def incidence_feasible(k,rows,u,v):
    """Exact abstract missing-incidence feasibility via independent column DP."""
    r=len(rows);masks=[tuple(i for i in range(r) if z>>i&1) for z in range(1,1<<r)
                       if z.bit_count()%2 and not(z>>u&1 and z>>v&1)]
    @lru_cache(None)
    def rec(left,remaining):
        if left==0:return not any(remaining)
        if sum(remaining)<left or any(x>left for x in remaining):return False
        for indices in masks:
            if all(remaining[i]>0 for i in indices):
                z=tuple(x-int(i in indices) for i,x in enumerate(remaining))
                if rec(left-1,z):return True
        return False
    return rec(k,tuple(rows))


def abstract_parity():
    r=dict(vectors=0,nonoverfull_profiles=0,deficient_edge_queries=0,major_edge_queries=0,feasible_major=0,all_major_feasible=0,positive_slack_profiles=0)
    for k in range(2,9):
        for size in range(1,4):
            for a in product(range(1,k),repeat=size):
                r['vectors']+=1;D=sum(a)
                if D<k or (D-k)%2:continue
                r['nonoverfull_profiles']+=1;t=(D-k)//2
                for u,v in combinations(range(size),2):
                    rows=[x+int(i in (u,v)) for i,x in enumerate(a)]
                    check(not incidence_feasible(k,rows,u,v),'Deficient edge impossible')
                    r['deficient_edge_queries']+=1
                all_feasible=True
                for u in range(size):
                    rows=[x+int(i==u) for i,x in enumerate(a)]+[1]
                    actual=incidence_feasible(k,rows,u,size)
                    expected=size==3 and t+1<=min([a[u]+2]+[a[i] for i in range(size) if i!=u])
                    check(actual==expected,'Odd critical incidence characterization')
                    r['major_edge_queries']+=1;r['feasible_major']+=actual;all_feasible &= actual
                if all_feasible:
                    check(size==3 and min(a)>=t+1 and t<=k-3,'Three-deficiency restriction')
                    r['all_major_feasible']+=1;r['positive_slack_profiles']+=int(t>0)
    return r


def run():
    rows=[];sat=[]
    for n,ms in enumerate(reps()):
        r=fresh(n);sr=fresh(n)
        for mask in ms:
            es=edges_of(n,mask);k=max(degrees(n,es),default=0);inspect(n,es,k,r)
            if n%2 and k:
                ec=counts(n,es)
                if all(e<=k*(s.bit_count()//2) for s,e in enumerate(ec)):
                    H,_,_=saturation(n,k,es,ec,degrees(n,es));inspect(n,H,k,sr)
        rows.append(r);sat.append(sr);print('[NEAR TIGHT] '+json.dumps(r),flush=True);print('[NEAR TIGHT SATURATED] '+json.dumps(sr),flush=True)
    # Three independently classified R29 nonoverfull critical cores.
    catalog=json.loads((Path(__file__).resolve().parent/'results/R29.json').read_text())['catalog']
    critical=[];boundary=[];controls=[]
    for row in catalog:
        n=row['n']
        for pattern in row['patterns']:
            es=make_core(n,[tuple(e) for e in pattern['direct']]);es=sorted(es)
            critical.append(critical_parity(n,es,3));r=fresh(n);inspect(n,es,3,r,expect=False);boundary.append(r)
    # Explicitly colorable higher-order controls from cyclic near-perfect
    # factors, plus one-edge slack perturbations of the R36 tight exteriors.
    for n,k in ((9,4),(11,4),(13,5)):
        es=[(u,v) for u,v in combinations(range(n),2) if ((u+v)*((n+1)//2))%n<k]
        check(verify_coloring(n,es,k,[((u+v)*((n+1)//2))%n for u,v in es]),'Cyclic control coloring')
        r=fresh(n);inspect(n,es,k,r)
        check(r['near_one']+r['near_two']>0 and r['above_k_lifts']>0,'Nonvacuous cyclic control')
        controls.append(dict(n=n,k=k,name='cyclic',edges=[list(z) for z in es],metrics=r))
    prior=json.loads((Path(__file__).resolve().parent/'results/R36.json').read_text())
    for c in prior['controls'][:2]:
        es=[tuple(e) for e in c['edges']];i=next(i for i,(u,v) in enumerate(es) if v<7)
        es=es[:i]+es[i+1:];r=fresh(9);inspect(9,es,6,r,only_pair=(7,8))
        check(r['near_one']==1 and r['lifts']==1,'Near-tight exterior perturbation')
        controls.append(dict(n=9,k=6,name='perturbed_R36',edges=[list(z) for z in es],metrics=r))
    a=abstract_profiles();parity=abstract_parity();print('[NEAR TIGHT CRITICAL] '+json.dumps(critical),flush=True);print('[NEAR TIGHT BOUNDARY] '+json.dumps(boundary),flush=True);print('[NEAR TIGHT CONTROLS] '+json.dumps(controls),flush=True);print('[NEAR TIGHT ABSTRACT] '+json.dumps(a),flush=True);print('[ODD CRITICAL ABSTRACT] '+json.dumps(parity),flush=True)
    return dict(orders=rows,saturated=sat,critical=critical,boundary=boundary,controls=controls,abstract=a,parity=parity)

if __name__=='__main__':run()

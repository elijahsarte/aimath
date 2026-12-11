"""R38: exposed-vertex conditioned safety in odd tight graphs. Read-only."""
import json
from itertools import combinations
from math import lcm
from functools import lru_cache
from fractions import Fraction
from critical_checks import ROOT, check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts, matchings
from safe_matching_checks import constraints
from residual_witness_checks import structural
from tight_block_packing_checks import saturation
from overfull_checks import verify_coloring
from strip_checks import make_core, independent_three


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible tight tight_eligible branches face_matchings safe_matchings unsafe_matchings cut_rows cardinal_guarantees cut_guarantees all_safe_branches safe_branches unsafe_only_branches mean_guarantees stratified_guarantees improved_mean_guarantees global_mean_guarantees global_stratified_guarantees residual_colorings residual_noncolorable lifts deficiency_rows direct_density_rows cross_capacity_checks analytic_guarantees analytic_improvements global_analytic_guarantees analytic_lower_rows rowwise_guarantees rowwise_only first_residual_failures alternative_lifts independent_negative_checks'.split(),0))


def crossing_capacity(n,edges,s,v):
    left=[u for u in range(n) if s>>u&1 and u!=v]
    adj={u:[] for u in left}
    for x,y in edges:
        if x==v or y==v or (s>>x&1)==(s>>y&1):continue
        if not s>>x&1:x,y=y,x
        adj[x].append(y)
    owner={}
    def aug(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in owner or aug(owner[y],seen):owner[y]=x;return True
        return False
    for x in left:aug(x,set())
    return len(owner)


def inspect(n,edges,k,r,expect=True):
    r['graphs']+=1
    if not k or not n%2:return None
    d=degrees(n,edges);ec=counts(n,edges);full=(1<<n)-1
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)):return None
    r['nonoverfull']+=1;r['eligible']+=int(n<3*k)
    if sum(d)!=k*(n-1):return None
    r['tight']+=1;r['tight_eligible']+=int(n<3*k)
    a=[k-x for x in d];vs=[v for v in range(n) if a[v]]
    check(sum(a)==k,'R38 tight deficiency')
    major,slack,old,_=constraints(n,edges,k)
    _,kept,_,_=structural(n,edges,k,major,slack)
    soft=[(s,t) for s,t in kept if t>0];tight=[s for s,t in slack.items() if not t]
    den=lcm(*(t+1 for s,t in soft)); mu=sum(t*(den//(t+1)) for s,t in soft)
    em={e:(1<<e[0])|(1<<e[1]) for e in edges}
    low={v:None for v in vs};bad={v:None for v in vs};good={};safe_lists={v:[] for v in vs};safe_counts={v:0 for v in vs};face_counts={v:0 for v in vs}
    card={};cut={};caps={};analytic_low={};analytic_bad={}
    adj=[0]*n
    for x,y in edges:adj[x]|=1<<y;adj[y]|=1<<x
    @lru_cache(None)
    def nu(s):
        if not s:return 0
        bit=s&-s;u=bit.bit_length()-1;rem=s^bit;ans=nu(rem);nb=adj[u]&rem
        while nb:
            b=nb&-nb;nb^=b;ans=max(ans,1+nu(rem^b))
        return ans
    bounds={}
    for v in vs:
        card[v]=True;cut[v]=True;lower=0;increments=[]
        for s,t in soft:
            u=int(bool(s>>v&1));size=s.bit_count()
            c0=min(size-u,n-size-(1-u));c=crossing_capacity(n,edges,s,v)
            ce=[e for e in edges if v not in e and (s>>e[0]&1)!=(s>>e[1]&1)]
            cc=max(map(len,matchings(n,ce)))
            check(c==cc and c<=c0,'R38 cut matching capacity')
            r['cross_capacity_checks']+=1;r['cut_rows']+=1;caps[v,s]=c
            hi=(c+u-1)//2
            # Internal capacity in both shores bounds crossing count from below.
            A=s&~(1<<v);B=(full^s)&~(1<<v)
            lo=max(0,s.bit_count()//2-nu(A),(B.bit_count()-2*nu(B)+u-1)//2)
            for shore in (A,B):
                sub=[e for e in edges if all(shore>>w&1 for w in e)]
                check(nu(shore)==max(map(len,matchings(n,sub))),'R38 independent internal capacity')
            check(lo<=hi,'R38 branch lower/upper compatibility')
            bounds[v,s]=(lo,hi);w=den//(t+1);lower+=w*lo
            if hi>t:increments.append(w*max(0,t+1-lo))
            r['analytic_lower_rows']+=1
            card[v]&=(c0+u-1)//2<=t;cut[v]&=hi<=t
        analytic_low[v]=lower;analytic_bad[v]=lower+min(increments) if increments else None
        check(not card[v] or cut[v],'R38 cut bound monotonic')
    for M in matchings(n,edges):
        if len(M)!=n//2:continue
        used=0;ms=[]
        for e in M:used|=em[e];ms.append(em[e])
        v=(full^used).bit_length()-1
        if v not in low:continue
        if any(sum(s&m==m for m in ms)!=s.bit_count()//2 for s in tight):continue
        r['face_matchings']+=1;face_counts[v]+=1
        vals=[]
        for s,t in soft:
            x=s.bit_count()//2-sum(s&m==m for m in ms);u=int(bool(s>>v&1));c=sum((s&m).bit_count()==1 for m in ms)
            check(2*x==c+u-1 and c<=caps[v,s],'R38 conditioned crossing identity')
            check(bounds[v,s][0]<=x<=bounds[v,s][1],'R38 analytic row bound')
            vals.append((x,t));r['deficiency_rows']+=1
        p=sum(x*(den//(t+1)) for x,t in vals)
        H=[e for e in edges if e not in M];hc=counts(n,H);hd=degrees(n,H)
        safe=all(hc[s]<=(k-1)*(s.bit_count()//2) for s in slack)
        r['direct_density_rows']+=len(slack)
        check(safe==all(x<=t for x,t in vals) and max(hd,default=0)<=k-1,'R38 reduced constraints')
        check([k-1-x for x in hd]==[x-int(i==v) for i,x in enumerate(a)],'R38 residual deficiency')
        low[v]=p if low[v] is None else min(low[v],p)
        if safe:
            r['safe_matchings']+=1;safe_counts[v]+=1;good.setdefault(v,M);safe_lists[v].append(M)
        else:
            check(p>=den,'R38 bad penalty');r['unsafe_matchings']+=1
            bad[v]=p if bad[v] is None else min(bad[v],p)
    check(all(face_counts.values()),'R38 positive exposed marginals')
    base=sum(a[v]*low[v] for v in vs)
    ab=sum(a[v]*analytic_low[v] for v in vs)
    check(ab<=base<=mu,'R38 stratified mean lower bound')
    ag=any(analytic_bad[v] is None for v in vs) or mu<sum(a[v]*analytic_bad[v] for v in vs)
    r['global_analytic_guarantees']+=ag
    global_old=mu<k*den
    global_new=any(bad[v] is None for v in vs) or mu<sum(a[v]*bad[v] for v in vs)
    r['global_mean_guarantees']+=global_old;r['global_stratified_guarantees']+=global_new
    check(not global_old or global_new,'R38 global monotonic')
    check(not ag or global_new,'R38 analytic global guarantee')
    rowbase={s:sum(a[v]*bounds[v,s][0] for v in vs) for s,t in soft}
    check(all(rowbase[s]<=t for s,t in soft),'R38 rowwise marginal lower bound')
    details=[]
    for v in vs:
        r['branches']+=1;r['cardinal_guarantees']+=card[v];r['cut_guarantees']+=cut[v]
        r['all_safe_branches']+=bad[v] is None
        r['safe_branches']+=v in good;r['unsafe_only_branches']+=v not in good
        check(not cut[v] or bad[v] is None,'R38 universal cut certificate')
        old_guarantee=mu<a[v]*den
        new_guarantee=bad[v] is None or mu<base+a[v]*(bad[v]-low[v])
        check(not old_guarantee or new_guarantee,'R38 conditional monotonic')
        check(not new_guarantee or v in good,'R38 branch guarantee')
        analytic=analytic_bad[v] is None or mu<ab+a[v]*(max(den,analytic_bad[v])-analytic_low[v])
        check(not old_guarantee or analytic,'R38 analytic monotonic')
        check(not analytic or new_guarantee,'R38 analytic branch guarantee')
        r['analytic_guarantees']+=analytic;r['analytic_improvements']+=analytic and not old_guarantee
        union=Fraction(0);impossible=False
        for s,t in soft:
            lo,hi=bounds[v,s]
            if hi<=t:continue
            if lo>t:impossible=True;break
            union+=min(Fraction(1),Fraction(t-rowbase[s],a[v]*(t+1-lo)))
        rowwise=not impossible and union<1
        check(not rowwise or v in good,'R38 rowwise conditional certificate')
        r['rowwise_guarantees']+=rowwise;r['rowwise_only']+=rowwise and not analytic
        r['mean_guarantees']+=old_guarantee;r['stratified_guarantees']+=new_guarantee;r['improved_mean_guarantees']+=new_guarantee and not old_guarantee
        if v in good:
            M=good[v];H=[e for e in edges if e not in M];col=checked_coloring(n,H,k-1)
            first_failed=col is None
            if first_failed:
                r['first_residual_failures']+=1
                if k==4:
                    ok,examined=independent_three(n,H);check(not ok,'R38 independent negative residual');r['independent_negative_checks']+=examined
                witness=dict(v=v,first=[list(e) for e in M],first_residual=[list(e) for e in H],repair=None)
                for M in safe_lists[v][1:]:
                    H=[e for e in edges if e not in M];col=checked_coloring(n,H,k-1)
                    if col is not None:
                        witness['repair']=[list(e) for e in M];r['alternative_lifts']+=1;break
                details.append(witness)
            if col is None:r['residual_noncolorable']+=1;continue
            r['residual_colorings']+=1
            cs=dict(zip(H,col,strict=True));lift=[k-1 if e in M else cs[e] for e in edges]
            check(verify_coloring(n,edges,k,lift),'R38 coloring lift');r['lifts']+=1
        elif expect:raise RuntimeError('R38 colorable control missing safe exposed branch')
    check(not global_new or good,'R38 global guarantee')
    return dict(deficiency=a,mean=[mu,k*den],baseline=base,den=den,repair_examples=details,branches=[dict(v=v,face=face_counts[v],safe=safe_counts[v],low=low[v],bad=bad[v],analytic_low=analytic_low[v],analytic_bad=analytic_bad[v],card=card[v],cut=cut[v]) for v in vs])


def run():
    rows=[];sat=[]
    for n,ms in enumerate(reps()):
        r=fresh(n);sr=fresh(n)
        for mask in ms:
            es=edges_of(n,mask);d=degrees(n,es);k=max(d,default=0)
            inspect(n,es,k,r)
            if n%2 and k:
                ec=counts(n,es)
                if all(e<=k*(s.bit_count()//2) for s,e in enumerate(ec)):
                    H,_,_=saturation(n,k,es,ec,d);inspect(n,H,k,sr)
        rows.append(r);sat.append(sr);print('[EXPOSED MATCHING] '+json.dumps(r),flush=True);print('[EXPOSED SATURATED] '+json.dumps(sr),flush=True)
    controls=[];boundary=[]
    for n,k in ((9,4),(11,4),(13,5)):
        es=[(u,v) for u,v in combinations(range(n),2) if ((u+v)*((n+1)//2))%n<k]
        r=fresh(n);w=inspect(n,es,k,r);check(r['tight']==1 and r['safe_branches']==r['branches'],'R38 cyclic control')
        controls.append(dict(n=n,k=k,edges=[list(e) for e in es],metrics=r,witness=w))
    # Deterministically sample tight graphs from unions of edge-disjoint near-perfect factors.
    # Input colorings are verified but never passed to inspect.
    state=381
    def shuffle(p):
        nonlocal state
        for i in range(len(p)-1,0,-1):
            state=(1664525*state+1013904223)&0xffffffff
            j=state%(i+1);p[i],p[j]=p[j],p[i]
    for n,k in ((9,4),(11,4)):
        done=0;attempts=0
        while done<30:
            attempts+=1;check(attempts<20000,'R38 sample construction exhausted')
            es=[];cs=[];seen=set()
            for c in range(k):
                for trial in range(200):
                    p=list(range(n));shuffle(p)
                    M=[tuple(sorted((p[i],p[i+1]))) for i in range(0,n-1,2)]
                    if not seen.intersection(M):break
                else:break
                seen.update(M);es.extend(M);cs.extend([c]*len(M))
            if len(es)!=k*(n//2):continue
            check(verify_coloring(n,es,k,cs),'R38 sampled input coloring')
            es=sorted(es);r=fresh(n);w=inspect(n,es,k,r)
            check(r['tight']==1 and r['safe_branches']==r['branches'],'R38 sample')
            controls.append(dict(n=n,k=k,edges=[list(e) for e in es],metrics=r,witness=w));done+=1
    catalog=json.loads((ROOT/'results/R29.json').read_text())['catalog']
    for row in catalog:
        n=row['n']
        for pattern in row['patterns']:
            es=sorted(make_core(n,[tuple(e) for e in pattern['direct']]));r=fresh(n);w=inspect(n,es,3,r,expect=False)
            check(r['tight']==1 and r['lifts']==0 and r['safe_branches']==0,'R38 critical boundary')
            boundary.append(dict(n=n,k=3,edges=[list(e) for e in es],metrics=r,witness=w))
    print('[EXPOSED CONTROLS] '+json.dumps(controls),flush=True);print('[EXPOSED BOUNDARY] '+json.dumps(boundary),flush=True)
    return dict(orders=rows,saturated=sat,controls=controls,boundary=boundary)

if __name__=='__main__':run()

"""R42: exact low-cut obstruction detection and local matching-budget pruning.
No input coloring is used to choose a matching; exact integer checks, read-only.
"""
import json
from functools import lru_cache
from itertools import combinations
from critical_checks import ROOT, check, degrees, checked_coloring
from oddset_checks import counts, matchings
from overfull_checks import verify_coloring
from safe_matching_checks import constraints, optimum
from residual_witness_checks import structural, adjacency


def components(a, vertices):
    while vertices:
        seen=0; todo=vertices&-vertices
        while todo:
            b=todo&-todo; todo^=b; seen|=b
            todo|=a[b.bit_length()-1]&vertices&~seen
        yield seen; vertices^=seen


def minimal(sets):
    out=[]
    for s in sorted(set(sets),key=lambda s:(s.bit_count(),s)):
        if not any(s&t==t for t in out):out.append(s)
    return out


def cubic_witnesses(n,edges):
    """DFS bridge detection: one-deficiency odd components or saturated odd bridge shores.
    Return inclusion-minimal witnesses (the candidate shores can be nested).
    """
    a=[[] for _ in range(n)]
    for u,v in edges:a[u].append(v);a[v].append(u)
    check(all(len(x)<=3 for x in a),'subcubic premise')
    enter=[-1]*n; clock=0; bad=[]
    for root in range(n):
        if enter[root]>=0:continue
        bridges=[]
        def dfs(v,parent):
            nonlocal clock
            enter[v]=clock;clock+=1;low=enter[v];s=1<<v;D=3-len(a[v])
            for u in a[v]:
                if u==parent:continue
                if enter[u]>=0:low=min(low,enter[u]);continue
                L,T,d=dfs(u,v);low=min(low,L);s|=T;D+=d
                if L>enter[v]:bridges.append((T,d))
            return low,s,D
        _,C,D=dfs(root,-1)
        if C.bit_count()%2 and D==1:bad.append(C)
        for S,d in bridges:
            if S.bit_count()%2 and d==0:bad.append(S)
            T=C^S
            if T.bit_count()%2 and D-d==0:bad.append(T)
    return minimal(bad)


def low_cut_witnesses(n,edges,l):
    """General palette: enumerate edge cuts of size <= l-2, then components.
    Every minimal overfull set is connected and has cut+global deficiency <= l-2.
    """
    if l<2:return []
    a=adjacency(n,edges);d=degrees(n,edges);full=(1<<n)-1;seen=set();bad=[]
    for q in range(min(l-2,len(edges))+1):
        for cut in combinations(edges,q):
            b=a.copy()
            for u,v in cut:b[u]^=1<<v;b[v]^=1<<u
            for s in components(b,full):
                if s in seen:continue
                seen.add(s)
                if not s.bit_count()%2:continue
                f=sum(l-d[v]+(a[v]&~s).bit_count() for v in range(n) if s>>v&1)
                if f<l:bad.append(s)
    return minimal(bad)


def local_budget(n,edges,k,major,s):
    """Minimum number of extra internal matched endpoints outside internal-degree-k set A.
    A vertex of A must match internally. All globally saturated vertices in S must
    be covered, but outside saturation and tight rows are relaxed. None is infeasible.
    """
    a=adjacency(n,edges); A=sum(1<<v for v in range(n) if s>>v&1 and (a[v]&s).bit_count()==k)
    B=sum(max(0,k-1-(a[v]&s).bit_count()) for v in range(n) if s>>v&1)
    budget=k-3-B; required=major&s; INF=n+1
    @lru_cache(None)
    def go(free):
        need=free&required
        if not need:return 0
        v=(need&-need).bit_length()-1; b=1<<v;rem=free^b
        best=INF; opts=a[v]&rem
        while opts:
            c=opts&-opts;opts^=c
            w=((b|c)&~A).bit_count() if c&s else 0
            best=min(best,w+go(rem^c))
        return min(best,INF)
    # Optional-optional edges cannot improve a nonnegative endpoint cost, hence omit.
    result=go((1<<n)-1)
    return B,A,budget,result,go.cache_info().currsize


def fresh(n):
    return dict(n=n,graphs=0,candidates=0,base_pruned=0,local_pruned=0,local_states=0,remaining=0,old_soft=0,new_soft=0,old_guarantee=0,new_guarantee=0,stronger=0,selected_safe=0,lifts=0,alternate_lifts=0,matching_checks=0,unsafe=0,minimal_witnesses=0,disjoint_pairs=0,cubic_checks=0,low_cut_checks=0,direct_rows=0,local_exact_checks=0)


def inspect(n,edges,k,r,exhaust=False,cut_control=False):
    major,slack,old,_=constraints(n,edges,k);r['graphs']+=1
    possible,kept,_,_=structural(n,edges,k,major,slack)
    r['candidates']+=len(possible); retained=[]; budgets={}
    for s,t in possible:
        B,A,budget,cost,states=local_budget(n,edges,k,major,s)
        budgets[s]=(B,A,budget,cost);r['local_states']+=states
        if budget<0:r['base_pruned']+=1
        elif cost>budget:r['local_pruned']+=1
        else:retained.append((s,t))
    r['remaining']+=len(retained)
    # Redo dominance after pruning, not before: a dominating row might be removed.
    reduced=[]
    for s,t in sorted(retained,key=lambda z:(z[1],z[0])):
        if not any(t>=u+(s^b).bit_count()//2 for b,u in reduced):reduced.append((s,t))
    previous=sorted(set([(s,t) for s,t in old if t==0]+kept))
    new=sorted(set([(s,t) for s,t in old if t==0]+reduced))
    r['old_soft']+=sum(t>0 for s,t in previous);r['new_soft']+=sum(t>0 for s,t in new)
    _,_,ob,od,_=optimum(n,edges,major,previous)
    M,p,b,d,_=optimum(n,edges,major,new)
    check(k*p<=b,'fractional bound')
    r['old_guarantee']+=ob<k*od;r['new_guarantee']+=b<k*d;r['stronger']+=b*od<ob*d
    # Exhaustive independent matching enumeration checks the local optimum when requested.
    allm=list(matchings(n,edges)) if exhaust else [M]
    if exhaust:
        for s,(B,A,budget,cost) in budgets.items():
            vals=[]
            for m in allm:
                used=sum((1<<u)+(1<<v) for u,v in m)
                if used&major&s != major&s:continue
                vals.append(sum(((1<<u|1<<v)&~A).bit_count() for u,v in m if s>>u&1 and s>>v&1))
            check(cost==min(vals,default=n+1),'independent local optimum');r['local_exact_checks']+=1
    def validate(m):
        used=sum((1<<u)+(1<<v) for u,v in m)
        if used&major!=major:return None
        H=[e for e in edges if e not in m];l=k-1;E=counts(n,H)
        bad=[s for s in slack if E[s]>l*(s.bit_count()//2)];W=minimal(bad)
        r['matching_checks']+=1;r['direct_rows']+=len(slack);r['unsafe']+=bool(W);r['minimal_witnesses']+=len(W)
        check(bool(W)==any(E[s]>l*(s.bit_count()//2) for s,t in new),'reduced rows not equivalent')
        for s in W:
            B,A,budget,cost=budgets[s]
            extra=sum(((1<<u|1<<v)&~A).bit_count() for u,v in m if s>>u&1 and s>>v&1)
            check(B+extra==l*s.bit_count()-2*E[s] and cost<=extra<=budget,'internal endpoint budget')
        if l==3:
            check(cubic_witnesses(n,H)==W,'cubic DFS mismatch');r['cubic_checks']+=1
            for A,B in combinations(W,2):
                check(not A&B,'subcubic minimal witnesses overlap');r['disjoint_pairs']+=1
        if cut_control and l<=4:
            check(low_cut_witnesses(n,H,l)==W,'general low cut mismatch');r['low_cut_checks']+=1
        return not W
    selected=validate(M);check(selected is not None and (selected or b>=k*d),'weighted guarantee failed')
    chosen=M if selected else None
    for m in allm:
        if m==M:continue
        ok=validate(m)
        if ok and chosen is None:chosen=m
    if chosen is None and not exhaust:
        for m in matchings(n,edges):
            if validate(m):chosen=m;break
    if chosen is not None:
        r['selected_safe']+=1;H=[e for e in edges if e not in chosen];c=checked_coloring(n,H,k-1)
        if c is None:
            # A safe residual need not be colorable; seek a different safe selection.
            for m in allm:
                if m==chosen:continue
                used=sum((1<<u)+(1<<v) for u,v in m)
                if used&major!=major:continue
                R=[e for e in edges if e not in m];E=counts(n,R)
                if any(E[s]>(k-1)*(s.bit_count()//2) for s in slack):continue
                col=checked_coloring(n,R,k-1)
                if col is not None:
                    H,c,chosen=R,col,m;r['alternate_lifts']+=1;break
        if c is not None:
            cmap=dict(zip(H,c));cmap.update({e:k-1 for e in chosen})
            check(verify_coloring(n,edges,k,[cmap[e] for e in edges]),'lift');r['lifts']+=1
    return chosen is not None


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text());atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text())
    rows=[]
    for n in range(2,9):
        r=fresh(n);pairs=list(combinations(range(n),2))
        for mask in atlas[str(n)]:
            es=[e for i,e in enumerate(pairs) if mask>>i&1];k=max(degrees(n,es),default=0)
            if n>=3*k or any(e>k*(s.bit_count()//2) for s,e in enumerate(counts(n,es))):continue
            check(inspect(n,es,k,r,exhaust=n<=7 or k==4,cut_control=n<=5),'atlas safe matching missing')
        rows.append(r);print('[LOW CUT ATLAS] '+json.dumps(r),flush=True)
    prior=json.loads((ROOT/'results/R38.json').read_text());controls=[];boundary=[]
    for key,out in [('controls',controls),('boundary',boundary)]:
        for x in prior[key]:
            n=x['n'];k=x['k'];es=[tuple(e) for e in x['edges']];r=fresh(n)
            ok=inspect(n,es,k,r,exhaust=True,cut_control=k<=4)
            check(ok==(key=='controls'),'R38 control classification')
            out.append(r)
    # General low-cut oracle on all simple graphs through five vertices, every palette 2..4.
    oracle=dict(graphs=0,cubic=0,low_cut=0,overfull=0,disjoint_pairs=0,quartic_controls=0,quartic_overlap=0)
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for m in range(1<<len(pairs)):
            es=[e for i,e in enumerate(pairs) if m>>i&1];E=counts(n,es);d=max(degrees(n,es),default=0)
            for l in range(max(2,d),5):
                W=minimal(s for s,e in enumerate(E) if e>l*(s.bit_count()//2));oracle['graphs']+=1;oracle['overfull']+=bool(W)
                check(low_cut_witnesses(n,es,l)==W,'labeled low cut');oracle['low_cut']+=1
                if l==3:check(cubic_witnesses(n,es)==W,'labeled cubic');oracle['cubic']+=1
    # Two disjoint subdivided K4s: odd near-cubic components, plus a bridge joining them.
    C=[e for e in combinations(range(4),2) if e!=(0,1)]+[(0,4),(1,4)]
    H=C+[(u+5,v+5) for u,v in C]
    for es in (H,H+[(4,9)]):
        W=cubic_witnesses(10,es);check(W==[31,992] and low_cut_witnesses(10,es,3)==W,'two disjoint witnesses control');oracle['disjoint_pairs']+=1
    # R27's palette-four overlapping and excess-two residual witnesses test the general cut rule.
    for x in json.loads((ROOT/'results/R27.json').read_text())['controls']:
        n=x['metrics']['n'];M={tuple(e) for e in x['matching']};H=[tuple(e) for e in x['edges'] if tuple(e) not in M]
        E=counts(n,H);W=minimal(s for s,e in enumerate(E) if e>4*(s.bit_count()//2))
        check(W and low_cut_witnesses(n,H,4)==W,'quartic control')
        oracle['quartic_controls']+=1;oracle['quartic_overlap']+=sum(bool(a&b) for a,b in combinations(W,2))
    print('[LOW CUT ORACLE] '+json.dumps(oracle),flush=True)
    return dict(orders=rows,controls=controls,boundary=boundary,oracle=oracle)

if __name__=='__main__':run()

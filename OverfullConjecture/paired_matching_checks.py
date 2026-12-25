"""R39: simultaneous two-color stripping in odd tight graphs; exact read-only checks."""
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from critical_checks import ROOT, check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts, matchings
from tight_block_packing_checks import saturation
from block_induction_checks import bipartition, bipartite_coloring
from overfull_checks import verify_coloring

def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs tight eligible palette_one face branches pair_branches pairs unions safe_unions unsafe_unions safe_pairs unsafe_pairs branch_safe branch_lifts no_pair branches_all_safe cardinal_universal cut_universal cut_rows direct_rows split_checks even_cycles nonempty_paths same_exposure constructive_low_palette first_safe_dead_end repair_branches independent_union_checks both_safe_but_union_unsafe second_exposure_queries second_exposure_safe cut_bound_checks degree_blocked_pairs'.split(),0))

def split_union(n,E,u,v):
    adj=[[] for _ in range(n)]
    for x,y in E:adj[x].append(y);adj[y].append(x)
    check([len(x) for x in adj]==[2-int(w==u)-int(w==v) for w in range(n)],'R39 union degrees')
    unseen=set(range(n));color={};cycles=paths=0
    while unseen:
        root=min(unseen);comp={root};stack=[root]
        while stack:
            x=stack.pop()
            for y in adj[x]:
                if y not in comp:comp.add(y);stack.append(y)
        unseen-=comp
        if len(comp)==1:
            check(u==v==root,'R39 isolate');continue
        ends=sorted(x for x in comp if len(adj[x])==1)
        if ends:
            check(u!=v and ends==sorted((u,v)) and len(comp)%2==1,'R39 path parity');root=u;paths+=1
        else:
            check(len(comp)%2==0,'R39 odd cycle');cycles+=1
        prev=None;x=root;c=int(bool(ends))
        while True:
            ns=[y for y in sorted(adj[x]) if y!=prev]
            if not ns:break
            y=ns[0];e=tuple(sorted((x,y)))
            if e in color:break
            color[e]=c;c=1-c;prev,x=x,y
    check(paths==int(u!=v) and set(color)==set(E),'R39 split completeness')
    ms=[tuple(e for e in sorted(color) if color[e]==c) for c in (0,1)]
    for M,w in zip(ms,(u,v),strict=True):
        check(len(M)==n//2 and len({z for e in M for z in e})==n-1 and all(w not in e for e in M),'R39 near perfect split')
    return ms,cycles,paths

def inspect(n,es,k,r,expect=True):
    r['graphs']+=1
    if not n%2 or not k or len(es)!=k*(n//2):return None
    d=degrees(n,es);h=n//2;ec=counts(n,es);odd=[s for s in range(1,1<<n) if s.bit_count()%2];t={s:k*(s.bit_count()//2)-ec[s] for s in odd}
    if min(t.values())<0:return None
    r['tight']+=1;r['eligible']+=n<3*k
    if k==1:r['palette_one']+=1;return None
    a=[k-x for x in d];vs=[v for v in range(n) if a[v]];check(sum(a)==k and min(a)>=0,'R39 deficiency')
    targets=[(u,v) for u,v in combinations_with_replacement(vs,2) if u!=v or a[u]>=2];r['branches']+=len(vs);r['pair_branches']+=len(targets)
    em={e:1<<i for i,e in enumerate(es)};vm={e:(1<<e[0])|(1<<e[1]) for e in es}
    tight=[s for s in odd if not t[s]];rows=[s for s in odd if 0<t[s]<2*(s.bit_count()//2)]
    masks={s:sum(em[e] for e in es if s&vm[e]==vm[e]) for s in rows+tight}
    face=[];first_safe={}
    for M in matchings(n,es):
        if len(M)!=h:continue
        v=next(w for w in range(n) if all(w not in e for e in M))
        if v not in vs:continue
        m=sum(em[e] for e in M)
        if any((m&masks[s]).bit_count()!=s.bit_count()//2 for s in tight):continue
        X=tuple(s.bit_count()//2-(m&masks[s]).bit_count() for s in rows)
        safe=all(x<=t[s] for s,x in zip(rows,X,strict=True));face.append((m,v,X,safe))
        if safe:first_safe.setdefault(v,m)
    r['face']+=len(face);check({v for _,v,_,_ in face}==set(vs),'R39 missing branch')
    unions={};tot=Counter();goodcount=Counter();witness={};extend=set();available=set();safe_available=set();maxima={};counterexample=None
    for (m,u,x,s1),(p,v,y,s2) in combinations(face,2):
        if m&p:continue
        key=tuple(sorted((u,v)))
        if key not in targets:
            r['degree_blocked_pairs']+=1;continue # repeated exposure exceeding deficiency cannot satisfy residual degree cap
        available.update(((m,v),(p,u)))
        values=tuple(i+j for i,j in zip(x,y,strict=True))
        maxima[key]=tuple(map(max,zip(maxima.get(key,values),values,strict=True)))
        r['pairs']+=1;tot[key]+=1;good=all(i+j<=t[s] for s,i,j in zip(rows,x,y,strict=True))
        check(not good or (s1 and s2),'R39 safe union implies safe factors')
        if good:
            r['safe_pairs']+=1;goodcount[key]+=1;witness.setdefault(key,m|p);safe_available.update(((m,v),(p,u)))
            if first_safe.get(u)==m:extend.add(u)
            if first_safe.get(v)==p:extend.add(v)
        else:
            r['unsafe_pairs']+=1
            if s1 and s2:
                r['both_safe_but_union_unsafe']+=1
                if counterexample is None:counterexample=dict(first=[list(e) for e in es if m&em[e]],second=[list(e) for e in es if p&em[e]],violated=next(s for s,z in zip(rows,values,strict=True) if z>t[s]))
        if m|p in unions:
            old=unions[m|p];check(old[:2]==[key,good],'R39 union consistency');old[2]+=1
        else:unions[m|p]=[key,good,1]
    for m,u,x,safe in face:
        if safe:
            for v in vs:
                if a[v]<=int(u==v):continue
                r['second_exposure_queries']+=1;check((m,v) in available,'R39 residual fractional existence');r['second_exposure_safe']+= (m,v) in safe_available
    for z,(key,good,multiplicity) in unions.items():
        u,v=key;E=[e for e in es if z&em[e]];H=[e for e in es if not z&em[e]]
        ms,cycles,paths=split_union(n,E,u,v)
        check(multiplicity==2**(cycles+paths-1),'R39 decomposition multiplicity')
        r['split_checks']+=1;r['even_cycles']+=cycles;r['nonempty_paths']+=paths;r['same_exposure']+=u==v
        dh=degrees(n,H);check(dh==[k-2-a[w]+int(w==u)+int(w==v) for w in range(n)],'R39 residual deficiency')
        hc=counts(n,H);direct=all(hc[s]<=(k-2)*(s.bit_count()//2) for s in odd)
        check(good==direct and max(dh,default=0)<=k-2,'R39 slack equivalence');r['direct_rows']+=len(odd)
        r['safe_unions']+=good;r['unsafe_unions']+=not good
    r['unions']+=len(unions)
    if n<=5:
        independent=set()
        for E in combinations(es,2*h):
            de=degrees(n,E)
            if max(de,default=0)>2 or bipartition(n,E) is None or any(de[w]<2-a[w] for w in range(n)):continue
            if any(sum(s&vm[e]==vm[e] for e in E)!=2*(s.bit_count()//2) for s in tight):continue
            independent.add(sum(em[e] for e in E))
        check(independent==set(unions),'R39 independent union coverage');r['independent_union_checks']+=1
    for u,v in targets:
        key=(u,v);card=cut=True
        for index,s in enumerate(rows):
            b=int(bool(s>>u&1))+int(bool(s>>v&1));size=s.bit_count();ca=min(2*size-b,2*(n-size)-(2-b))
            cross=[e for e in es if (s>>e[0]&1)!=(s>>e[1]&1)];dc=degrees(n,cross)
            cap=min(ca,len(cross),*(sum(min(dc[w],2-int(w==u)-int(w==v)) for w in range(n) if bool(s>>w&1)==side) for side in (True,False)))
            ca-=(ca-b)%2;cap-=(cap-b)%2
            check(cap<=ca,'R39 cut monotonic')
            if key in maxima:
                check(maxima[key][index]<=(cap+b-2)//2,'R39 actual max exceeds cut bound');r['cut_bound_checks']+=1
            card &= (ca+b-2)//2<=t[s];cut &= (cap+b-2)//2<=t[s];r['cut_rows']+=1
        r['no_pair']+=not tot[key];r['branch_safe']+=bool(goodcount[key]);r['branches_all_safe']+=bool(tot[key]) and tot[key]==goodcount[key]
        r['cardinal_universal']+=card and bool(tot[key]);r['cut_universal']+=cut and bool(tot[key]);check(not cut or tot[key]==goodcount[key],'R39 cut bound')
        if not goodcount[key]:check(not expect,'R39 positive branch no safe pair');continue
        z=witness[key];options=[z]+[q for q,(b,g,_) in unions.items() if b==key and g and q!=z]
        for z in options:
            E=[e for e in es if z&em[e]];H=[e for e in es if not z&em[e]]
            if k<=4:
                check(bipartition(n,H) is not None,'R39 low-degree odd cycle');c=bipartite_coloring(n,H,k-2)[0] if H else [];r['constructive_low_palette']+=1
            else:c=checked_coloring(n,H,k-2)
            if c is not None:break
        check(c is not None,'R39 safe pair no coloring lift')
        ms,_,_=split_union(n,E,u,v);cs=dict(zip(H,c,strict=True));cs.update({e:k-2+i for i,M in enumerate(ms) for e in M})
        check(verify_coloring(n,es,k,[cs[e] for e in es]),'R39 pair lift');r['branch_lifts']+=1
    repairs=[]
    for v,m in first_safe.items():
        if v in extend:continue
        r['first_safe_dead_end']+=1;found=next((z for key,z in witness.items() if v in key),None);r['repair_branches']+=found is not None
        repairs.append(dict(v=v,first=[list(e) for e in es if m&em[e]],alternative=None if found is None else [list(e) for e in es if found&em[e]]))
    return dict(repairs=repairs, individually_safe_counterexample=counterexample)

def run():
    orders=[];sat=[]
    for n,masks in enumerate(reps()):
        r=fresh(n);sr=fresh(n)
        for mask in masks:
            es=edges_of(n,mask);d=degrees(n,es);k=max(d,default=0);inspect(n,es,k,r)
            if n%2 and k:
                ec=counts(n,es)
                if all(e<=k*(s.bit_count()//2) for s,e in enumerate(ec)):
                    H,_,_=saturation(n,k,es,ec,d);inspect(n,H,k,sr)
        orders.append(r);sat.append(sr);print('[PAIRED MATCHING] '+json.dumps(r),flush=True);print('[PAIRED SATURATED] '+json.dumps(sr),flush=True)
    prior=json.loads((ROOT/'results/R38.json').read_text(encoding='utf-8'));controls=[];boundary=[]
    for label,group,expect in [('controls',controls,True),('boundary',boundary,False)]:
        for item in prior[label]:
            n=item['n'];k=item['k'];es=[tuple(e) for e in item['edges']];r=fresh(n);w=inspect(n,es,k,r,expect)
            group.append(dict(n=n,k=k,edges=item['edges'],metrics=r,witness=w))
        print('[PAIRED '+label.upper()+'] '+json.dumps(group),flush=True)
    return dict(orders=orders,saturated=sat,controls=controls,boundary=boundary)

if __name__=='__main__':run()

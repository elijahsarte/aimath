"""R33: disjoint deficient-block tight representatives and simultaneous contraction."""
import json
from itertools import combinations, product
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from saturation_checks import tight_sets
from oddset_checks import counts
from contraction_checks import small_color
from overfull_checks import verify_coloring
from cut_checks import petersen_minus_vertex
from dense_checks import cyclic_factorization


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible saturated additions blocks maximal_pairs overlapping_pairs subtraction_steps representatives nontrivial_reps nonsingleton_blocks multi_nonsingleton packing_checks complement_bounds strict_complement_bounds high_r_checks high_r_singletons quotient_checks quotient_odd_rows simple_quotients small_quotients simultaneous_quotients palette_reserve_checks palette_reserve_success glues restrictions inside_obstructions quotient_obstructions'.split(),0))


def saturation(n,k,es,ec,d):
    em=set(es); tight=tight_sets(n,k,ec); added=0
    for a,b in combinations(range(n),2):
        if (a,b) in em or max(d[a],d[b])>=k: continue
        m=(1<<a)|(1<<b)
        if any(s&m==m for s in tight): continue
        em.add((a,b)); d[a]+=1; d[b]+=1; added+=1
        for s in range(1<<n):
            if s&m==m: ec[s]+=1
        tight=tight_sets(n,k,ec)
    es=sorted(em)
    check(ec==counts(n,es) and d==degrees(n,es),'Saturation bookkeeping')
    check(all(e<=k*(s.bit_count()//2) for s,e in enumerate(ec)),'Saturation density')
    check(all((a,b) in em or any(s&((1<<a)|(1<<b))==((1<<a)|(1<<b)) for s in tight) for a,b in combinations([v for v in range(n) if d[v]<k],2)),'Saturation maximality')
    return es,tight,added


def reserve_coloring(q,qe,big,k):
    """Two contracted stars: disjoint palettes for exterior, links, and bipartite ports."""
    a,b=big; outside=[i for i in range(q) if i not in big]; ix={v:i for i,v in enumerate(outside)}
    t=len(outside); L=0 if t<=1 else t-(t%2==0)
    links=[i for i,e in enumerate(qe) if set(e)=={a,b}]
    ports=[i for i,e in enumerate(qe) if sum(v in big for v in e)==1]
    ext=[i for i,e in enumerate(qe) if all(v not in big for v in e)]
    pe=[qe[i] for i in ports]; delta=max(degrees(q,pe),default=0)
    if L+len(links)+delta>k: return None
    col=[-1]*len(qe); ec=cyclic_factorization(t) if t>=2 else {}
    check(len(set(qe[i] for i in ext))==len(ext),'Exterior must be simple')
    for i in ext: col[i]=ec[tuple(sorted(ix[v] for v in qe[i]))]
    for j,i in enumerate(links): col[i]=L+j
    # Alternating-path insertion for a bipartite multigraph; edge IDs, not pairs.
    pc={}; palette=set(range(delta))
    for i in ports:
        u,v=qe[i]; check((u in big)!=(v in big),'Port bipartition')
        used=lambda w:{c for j,c in pc.items() if w in qe[j]}
        x=min(palette-used(u)); y=min(palette-used(v))
        if x!=y:
            seen={u}; todo=[u]; chain=set()
            while todo:
                w=todo.pop()
                for j,c in pc.items():
                    if c not in (x,y) or w not in qe[j]: continue
                    chain.add(j); z=next(z for z in qe[j] if z!=w)
                    if z not in seen: seen.add(z); todo.append(z)
            check(v not in seen,'Alternating path contradicts bipartition')
            for j in chain: pc[j]=x+y-pc[j]
        pc[i]=y
    for i,c in pc.items(): col[i]=L+len(links)+c
    check(verify_coloring(q,qe,k,col),'Reserved palette construction')
    return col


def contract(n,k,es,ec,d,sets,row,original):
    # All blocks, including singleton parts, form a partition. Occurrence IDs retain parallel edges.
    covered=0; parts=[]
    for s in sets:
        check(not covered&s and s.bit_count()%2==1 and ec[s]==k*(s.bit_count()//2),'Disjoint tight parts')
        covered|=s; parts.append(s)
    parts.extend(1<<v for v in range(n) if not covered>>v&1)
    owner={v:i for i,s in enumerate(parts) for v in range(n) if s>>v&1}
    inside=[[] for _ in parts]; out=[]; qe=[]
    for i,(u,v) in enumerate(es):
        a,b=owner[u],owner[v]
        if a==b: inside[a].append(i)
        else: out.append(i); qe.append(tuple(sorted((a,b))))
    q=len(parts); qd=degrees(q,qe)
    check(max(qd,default=0)<=k,'Quotient degree cap')
    for i,s in enumerate(parts):
        check(qd[i]+sum(k-d[v] for v in range(n) if s>>v&1)==k,'Quotient deficiency identity')
    # No use of simple-graph counts on the multigraph.
    masks=[(1<<a)|(1<<b) for a,b in qe]
    for t in range(1,1<<q):
        if not t.bit_count()%2: continue
        u=0; eliminated=0
        for i,s in enumerate(parts):
            if t>>i&1: u|=s; eliminated+=ec[s]
        e=sum(t&m==m for m in masks)
        check(u.bit_count()%2 and ec[u]==e+eliminated and k*(t.bit_count()//2)-e==k*(u.bit_count()//2)-ec[u]>=0,'Simultaneous contraction slack')
        row['quotient_odd_rows']+=1
    row['quotient_checks']+=1
    row['simple_quotients']+=int(len(set(qe))==len(qe)); row['small_quotients']+=int(q<=4)
    big=[i for i,s in enumerate(parts) if s.bit_count()>1]
    row['simultaneous_quotients']+=int(len(big)>=2)
    if original is not None:
        check(verify_coloring(q,qe,k,[original[i] for i in out]),'Original quotient restriction')
        row['restrictions']+=1
    # Independent quotient coloring, except unchanged whole graph where the input witness suffices.
    if q<=4: qc=small_color(q,qe,k)
    elif not big and original is not None: qc=tuple(original[i] for i in out)
    else: qc=checked_coloring(q,qe,k)
    if len(big)==2:
        a,b=big; outside=[i for i in range(q) if i not in big]; t=len(outside)
        p=qe.count(tuple(sorted((a,b))))
        # All port edges form a bipartite multigraph; p parallel links are separate.
        portdeg=max([qd[a]-p,qd[b]-p]+[sum(v in e and (a in e or b in e) for e in qe) for v in outside])
        L=0 if t<=1 else t-(t%2==0)
        row['palette_reserve_checks']+=1
        if L+p+portdeg<=k:
            row['palette_reserve_success']+=1; check(qc is not None and reserve_coloring(q,qe,big,k) is not None,'Palette reserve sufficient condition')
    col=[-1]*len(es)
    for i,c in zip(out,qc or []): col[i]=c
    failed=False
    for j,s in enumerate(parts):
        vs=[v for v in range(n) if s>>v&1]; ix={v:i for i,v in enumerate(vs)}
        ids=inside[j]; ie=[(ix[es[i][0]],ix[es[i][1]]) for i in ids]
        if original is not None and len(vs)>8: ic=[original[i] for i in ids]
        else: ic=checked_coloring(len(vs),ie,k)
        if ic is None:
            failed=True; row['inside_obstructions']+=1; continue
        check(verify_coloring(len(vs),ie,k,ic),'Internal coloring')
        if qc is None: continue
        missing={v:set(range(k)) for v in vs}
        for i,c in zip(ids,ic):
            for v in es[i]: missing[v].remove(c)
        check(sorted(c for cs in missing.values() for c in cs)==list(range(k)),'Unique missing vertex')
        perm={}
        for i,e,c in zip(out,qe,qc):
            if j not in e: continue
            v=next(v for v in es[i] if owner[v]==j)
            check(c not in perm and bool(missing[v]),'Port assignment')
            perm[c]=min(missing[v]); missing[v].remove(perm[c])
        check(len(set(perm.values()))==len(perm),'Port injection')
        perm.update(zip([c for c in range(k) if c not in perm],[c for c in range(k) if c not in perm.values()]))
        inv={v:u for u,v in perm.items()}
        for i,c in zip(ids,ic): col[i]=inv[c]
    if qc is None: row['quotient_obstructions']+=1
    if not failed and qc is not None:
        check(verify_coloring(n,es,k,col) and original is not None,'Simultaneous coloring glue'); row['glues']+=1
    else: check(original is None,'Colorable graph factor failure')


def inspect(n,k,es,row,known=None,expect=True):
    row['graphs']+=1
    if not k: return
    d=degrees(n,es); ec=counts(n,es)
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)): return
    row['nonoverfull']+=1; row['eligible']+=int(n<3*k)
    es,tight,added=saturation(n,k,es,ec,d); row['saturated']+=1; row['additions']+=added
    low=[v for v in range(n) if d[v]<k]; r=len(low); D=sum(k-d[v] for v in low); lowmask=sum(1<<v for v in low)
    blocks={}
    for v in low:
        union=0
        for s in tight:
            if s>>v&1: union|=s
        check(union in tight,'Maximal tight block'); blocks.setdefault(union,[]).append(v)
    row['blocks']+=len(blocks)
    for a,b in combinations(blocks,2):
        check(not(a&b&lowmask) and (a&b).bit_count()%2==0,'Distinct maximal blocks intersect evenly')
        row['maximal_pairs']+=1; row['overlapping_pairs']+=int(bool(a&b))
    em=set(es)
    for a,vs in blocks.items():
        check(a&lowmask==sum(1<<v for v in vs),'Block membership')
        check(all(tuple(sorted((v,w))) in em for v in vs for w in low if w not in vs),'Cross-block deficiency clique')
    if r>k//2+1 and len(blocks)>1:
        row['high_r_checks']+=1; check(all(len(vs)==1 for vs in blocks.values()),'Large deficient population forces singleton blocks'); row['high_r_singletons']+=1
    if D>k: check(len(blocks)>1,'Large total deficiency needs several blocks')
    # Retain each entire deficient block, disjointify in deterministic order.
    selected=[]; trimmed=[]
    for a,vs in sorted(blocks.items()):
        s=a; bm=sum(1<<v for v in vs); b=len(vs); Di=sum(k-d[v] for v in vs)
        for t in selected:
            i=s&t
            if not i: continue
            check(i.bit_count()%2==0,'Distinct deficient blocks cannot have odd intersection')
            s^=i; check(s in tight and s&lowmask==bm,'Even uncrossing preserves block'); row['subtraction_steps']+=1
        selected.append(s); row['representatives']+=1; row['nontrivial_reps']+=int(s.bit_count()>1)
        # For a singleton block the singleton itself is always tight.
        t=s if b>1 else bm; trimmed.append(t)
        if b<=1: continue
        row['nonsingleton_blocks']+=1; z=s.bit_count(); check(z>=k and z%2,'Tight size bound')
        if r>b: check(z>=k+1+(k%2),'Cross-adjacent deficient vertices exclude a tight K_k')
        a_missing=(z-1)*(z-k)//2
        req=Di+b*(r-b)+b*(z-k-1)
        # Each missing internal edge contributes at most once, plus one extra if both ends deficient.
        missing=[(u,v) for u,v in combinations(range(n),2) if s>>u&1 and s>>v&1 and (u,v) not in em]
        inc=sum((u in vs)+(v in vs) for u,v in missing)
        check(len(missing)==a_missing and req<=inc<=a_missing+b*(b-1)//2 and inc<=2*a_missing,'Complement incidence bound')
        row['complement_bounds']+=1; row['strict_complement_bounds']+=int(a_missing+b*(b-1)//2<2*a_missing)
    if n<3*k:
        bgs=[s for s in trimmed if s.bit_count()>1]; check(len(bgs)<=2,'Three disjoint nontrivial tight sets'); row['packing_checks']+=1
        if len(bgs)==2:
            check(n>=2*(k+1+k%2),'Two-block packing')
    row['multi_nonsingleton']+=int(sum(len(vs)>1 for vs in blocks.values())>=2)
    if known is not None:
        check(added==0,'Targeted control must already be maximal'); original=known
    else: original=checked_coloring(n,es,k)
    check((original is not None)==expect,'Saturated coloring classification')
    if original is not None: check(verify_coloring(n,es,k,original),'Input coloring witness')
    # Test the nontrivial representatives; singleton contraction is identity.
    for ss in (selected,trimmed) if selected!=trimmed else (selected,):
        if not any(s.bit_count()>1 for s in ss): continue
        contract(n,k,es,ec,d,ss,row,original)


def two_block_control():
    k=7; s=9
    triples=[(0,1,6),(0,2,2),(0,4,1),(0,5,4),(0,6,5),(0,7,0),(0,8,3),(1,3,2),(1,4,0),(1,5,5),(1,6,1),(1,7,3),(1,8,4),(2,3,4),(2,4,5),(2,5,0),(2,6,3),(2,7,6),(2,8,1),(3,5,1),(3,8,5),(4,5,3),(4,6,2),(4,7,4),(4,8,6),(5,6,6),(5,8,2),(6,8,0)]
    # Independent palette permutations allow the four cross edges and one extra link.
    ports=[(3,3,0,0),(3,7,3,1),(7,3,1,3),(7,7,2,2),(6,6,4,4)]
    perm={cb:ca for u,v,ca,cb in ports}; perm.update(zip([c for c in range(k) if c not in perm],[c for c in range(k) if c not in perm.values()]))
    full=sorted(triples+[(u+s,v+s,perm[c]) for u,v,c in triples]+[(u,v+s,ca) for u,v,ca,cb in ports])
    es=[(u,v) for u,v,c in full]; cs=[c for u,v,c in full]
    check(verify_coloring(2*s,es,k,cs),'Two-block control coloring')
    row=fresh(2*s); inspect(2*s,k,es,row,cs)
    check(row['multi_nonsingleton']==1 and row['simultaneous_quotients']>=1 and row['small_quotients']>=1 and row['palette_reserve_success']>=1,'Two-block control not exercised')
    return dict(k=k,edges=[list(e) for e in es],colors=cs,metrics=row)


def high_r_control():
    # R18's sharpness family, chosen to exercise the new large-r conclusion.
    k=5; n=14
    es=sorted([(u,k+v) for u in range(k) for v in range(k)]+list(combinations(range(2*k,n),2)))
    cs=[(u+v)%k for u,v in es]; a=fresh(n); inspect(n,k,es,a,cs)
    check(a['high_r_checks']==a['high_r_singletons']==1 and a['blocks']==4,'High-r control not exercised')
    return dict(k=k,edges=[list(e) for e in es],colors=cs,metrics=a)


def reserve_controls():
    # All exterior simple graphs on 0..3 vertices, all port multiplicities 0..2,
    # all 0..2 parallel links. Each is colored at the sufficient budget.
    rows=[]
    for t in range(4):
        row=dict(exterior=t,profiles=0,positive=0,strict_budget=0,parallel=0)
        ep=list(combinations(range(2,t+2),2)); pp=[(v,w) for v in range(2) for w in range(2,t+2)]
        L=0 if t<=1 else t-(t%2==0)
        for mult in product(range(3),repeat=len(pp)):
            pe=[e for e,m in zip(pp,mult) for _ in range(m)]; delta=max(degrees(t+2,pe),default=0)
            for p in range(3):
                k=L+p+delta
                for mask in range(1<<len(ep)):
                    qe=pe+[(0,1)]*p+[e for i,e in enumerate(ep) if mask>>i&1]
                    c=reserve_coloring(t+2,qe,[0,1],k)
                    check(c is not None and verify_coloring(t+2,qe,k,c),'Reserve control')
                    row['profiles']+=1; row['positive']+=int(k>0); row['parallel']+=int(len(set(qe))<len(qe))
                    row['strict_budget']+=int(k>0 and reserve_coloring(t+2,qe,[0,1],k-1) is None)
        rows.append(row)
    return rows


def run():
    rows=[]; fixed=[]
    for n,ms in enumerate(reps()):
        a=fresh(n); b=fresh(n)
        for m in ms:
            es=edges_of(n,m); k=max(degrees(n,es),default=0)
            inspect(n,k,es,a)
            if n<=6:
                for l in range(k+1,n): inspect(n,l,es,b)
        rows.append(a); fixed.append(b); print('[BLOCK PACKING] '+json.dumps(a),flush=True)
    p=petersen_minus_vertex(); u,v=p[0]
    gadget=sorted(p[1:]+[(a,b) for a,b in combinations(range(9,13),2) if (a,b)!=(9,10)]+[(u,9),(v,10)])
    boundary=[]
    for n,es in [(9,p),(13,gadget)]:
        a=fresh(n); inspect(n,3,es,a,expect=False); boundary.append(a)
    control=two_block_control(); print('[BLOCK PACKING CONTROL] '+json.dumps(control),flush=True)
    high=high_r_control(); reserve=reserve_controls()
    print('[BLOCK PACKING HIGH R] '+json.dumps(high),flush=True)
    print('[BLOCK PACKING RESERVE] '+json.dumps(reserve),flush=True)
    return dict(orders=rows,fixed=fixed,boundary=boundary,control=control,high_r=high,reserve=reserve)

if __name__=='__main__': run()

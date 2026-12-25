"""R24: blockwise density and palette gluing; exact, read-only, stdlib."""
import json
from itertools import combinations
from critical_checks import ROOT, check, degrees, checked_coloring
from oddset_checks import counts, matchings
from induction_checks import components
from overfull_checks import verify_coloring


def compact(edges):
    vs=sorted({v for e in edges for v in e})
    idx={v:i for i,v in enumerate(vs)}
    return vs, [(idx[u],idx[v]) for u,v in edges]


def tree(edges):
    """Split a connected nonempty edge set at a cutvertex, preserving original labels."""
    vs, es=compact(edges)
    for v in vs:
        i=vs.index(v)
        parts=[set(vs[j] for j in c) for c in components(len(vs),[e for e in es if i not in e]) if c!=[i]]
        if len(parts)>1:
            children=[tree(tuple(e for e in edges if any(w in p for w in e))) for p in parts]
            flat=[e for child in children for e in child[1]]
            check(len(flat)==len(edges) and set(flat)==set(edges),'split edge partition')
            for a,b in combinations(children,2):
                check({w for e in a[1] for w in e}&{w for e in b[1] for w in e}=={v},'split intersection')
            return v,edges,children
    return None,edges,[]


def leaves(t):
    if not t[2]: yield t[1]
    else:
        for c in t[2]: yield from leaves(c)


def nonoverfull(n,edges,k):
    return all(e<=k*(s.bit_count()//2) for s,e in enumerate(counts(n,edges)) if s.bit_count()%2)


def bipartition(n,edges):
    adj=[[] for _ in range(n)]
    for u,v in edges: adj[u].append(v); adj[v].append(u)
    sides=[-1]*n
    for v in range(n):
        if sides[v]>=0: continue
        sides[v]=0; stack=[v]
        while stack:
            u=stack.pop()
            for w in adj[u]:
                if sides[w]==sides[u]: return None
                if sides[w]<0: sides[w]=1-sides[u]; stack.append(w)
    return sides


def bipartite_coloring(n,edges,k):
    """Constructive Konig coloring by alternating-path switches, no exact search."""
    check(bipartition(n,edges) is not None and max(degrees(n,edges),default=0)<=k,'bipartite premise')
    colors={}; swaps=0
    for u,v in edges:
        used=lambda w:{c for e,c in colors.items() if w in e}
        a=min(set(range(k))-used(u)); b=min(set(range(k))-used(v))
        if a!=b:
            # The a-b component of u cannot contain v: a is missing at u,
            # b at v, so such a path would have even length, contrary to bipartition.
            seen={u}; stack=[u]; chain=set()
            while stack:
                w=stack.pop()
                for e,c in colors.items():
                    if w in e and c in (a,b):
                        chain.add(e); z=e[1] if e[0]==w else e[0]
                        if z not in seen: seen.add(z); stack.append(z)
            check(v not in seen,'bipartite alternating path parity')
            for e in chain: colors[e]=a+b-colors[e]
            swaps+=bool(chain)
        colors[u,v]=b
        check(verify_coloring(n,list(colors),k,list(colors.values())),'bipartite insertion invalid')
    return tuple(colors[e] for e in edges),swaps


def leaf_info(edges,l):
    vs,es=compact(edges); d=max(degrees(len(vs),es),default=0)
    regular=d<l or len(vs)<3*d or d<=1
    bip=bipartition(len(vs),es) is not None
    return vs,es,d,regular,bip


def glue(t,l,row):
    v,edges,children=t
    if not children:
        vs,es,d,regular,bip=leaf_info(edges,l)
        check(regular or bip,'unjustified block coloring')
        if bip:
            col,swaps=bipartite_coloring(len(vs),es,l)
            row['bipartite_leaf_colorings']+=1; row['alternating_swaps']+=swaps
        else:
            col=checked_coloring(len(vs),es,l)
            check(col is not None,'conditional leaf coloring failed')
        return dict(zip(edges,col,strict=True))
    out={}
    for child in children:
        c=glue(child,l,row)
        used={a for e,a in out.items() if v in e}; need={a for e,a in c.items() if v in e}
        free=sorted(set(range(l))-used)
        check(len(need)<=len(free),'articulation palette capacity')
        perm=dict(zip(sorted(need),free[:len(need)],strict=True))
        perm.update(zip(sorted(set(range(l))-need),sorted(set(range(l))-set(perm.values())),strict=True))
        check(len(set(perm.values()))==l,'not a palette permutation')
        if out: row['palette_glues']+=1
        out.update({e:perm[a] for e,a in c.items()})
    check(set(out)==set(edges) and verify_coloring(max(max(e) for e in edges)+1,list(edges),l,[out[e] for e in edges]),'articulation gluing invalid')
    return out


def fresh(n):
    return dict(n=n,eligible_nonoverfull=0,matching_candidates=0,degree_saturating=0,density_equivalences=0,overfull_residual=0,safe=0,component_steps=0,block_steps=0,bipartite_steps=0,block_only_steps=0,bipartite_only_steps=0,graphs_with_component_step=0,graphs_with_block_step=0,graphs_with_bipartite_step=0,graphs_without_step=0,previously_unresolved=0,recovered=0,extra_witnesses=0,palette_glues=0,bipartite_leaf_colorings=0,alternating_swaps=0)


def classify(n,edges,k,M,row):
    row['matching_candidates']+=1
    l=k-1; removed=set(M); covered=[v for e in M for v in e]
    check(len(covered)==len(set(covered)) and len(removed)==len(M) and removed<=set(edges),'invalid matching')
    rem=tuple(e for e in edges if e not in removed)
    deg=degrees(n,rem)
    if max(deg,default=0)>l: return (False,False,False)
    row['degree_saturating']+=1
    forest=[]; old=True
    for vertices in components(n,rem):
        s=set(vertices); es=tuple(e for e in rem if e[0] in s and e[1] in s)
        d=max(deg[v] for v in vertices)
        old &= d<l or len(vertices)<3*d or d<=1
        if es: forest.append(tree(es))
    info=[leaf_info(es,l) for t in forest for es in leaves(t)]
    local=all(nonoverfull(len(vs),es,l) for vs,es,*_ in info)
    whole=nonoverfull(n,rem,l)
    check(local==whole,'block density equivalence failed')
    row['density_equivalences']+=1
    if not whole:
        row['overfull_residual']+=1; return (False,False,False)
    row['safe']+=1
    block=all(regular for _,_,_,regular,bip in info)
    extended=all(regular or bip for _,_,_,regular,bip in info)
    check(not old or block,'component step lost by block split')
    # A component of degree l with order <3l has each degree-l block below 3l.
    row['component_steps']+=old; row['block_steps']+=block; row['bipartite_steps']+=extended
    row['block_only_steps']+=block and not old; row['bipartite_only_steps']+=extended and not block
    if extended and not old:
        out={e:l for e in M}
        for t in forest: out.update(glue(t,l,row))
        check(set(out)==set(edges) and verify_coloring(n,edges,k,[out[e] for e in edges]),'new induction witness invalid')
        row['extra_witnesses']+=1
    return old,block,extended


def run():
    atlas=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    atlas['8']=json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
    rows=[]; unresolved=[]
    for n in range(2,9):
        pairs=list(combinations(range(n),2)); row=fresh(n)
        for mask in atlas[str(n)]:
            edges=[e for j,e in enumerate(pairs) if mask>>j&1]
            k=max(degrees(n,edges),default=0)
            if n>=3*k or not nonoverfull(n,edges,k): continue
            c=checked_coloring(n,edges,k); check(c is not None,'eligible coloring missing')
            row['eligible_nonoverfull']+=1
            choices=matchings(n,edges) if n<=7 else (tuple(e for e,a in zip(edges,c) if a==i) for i in range(k))
            flags=[False]*3
            for M in choices:
                flags=[a or b for a,b in zip(classify(n,edges,k,M,row),flags)]
            for key,flag in zip(('graphs_with_component_step','graphs_with_block_step','graphs_with_bipartite_step'),flags): row[key]+=flag
            if not flags[0]:
                row['previously_unresolved']+=1; row['recovered']+=flags[2]
                unresolved.append(dict(n=n,k=k,mask=mask,block=flags[1],extended=flags[2]))
            row['graphs_without_step']+=not flags[2]
        rows.append(row); print('[BLOCK INDUCTION] '+json.dumps(row),flush=True)
    # Independent higher-palette examples, both in conjecture range. First is nonbipartite
    # with a cut bridge; second is a large biconnected bipartite residual.
    controls=[]
    e1=sorted({tuple(sorted((a+i,a+(i+1)%5))) for a in (0,5) for i in range(5)}|{(0,5)})
    e2=[(i,5+(i+j)%5) for i in range(5) for j in range(3)]
    for es,M,expected in [(e1,((0,6),),(False,True,True)),(e2,((0,1),),(False,False,True))]:
        edges=sorted(es+list(M)); row=fresh(10)
        check(max(degrees(10,edges))==4 and nonoverfull(10,edges,4),'control graph premise')
        check(classify(10,edges,4,M,row)==expected,'nontrivial control failed')
        controls.append(row)
    # Non-overfull/noncolorable Petersen-minus-vertex: no safe matching exists.
    petersen=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    boundary_edges=sorted(tuple(sorted(e)) for e in petersen if 9 not in e)
    boundary=fresh(9)
    check(nonoverfull(9,boundary_edges,3) and checked_coloring(9,boundary_edges,3) is None,'boundary premise')
    for M in matchings(9,boundary_edges): classify(9,boundary_edges,3,M,boundary)
    check(boundary['safe']==0 and boundary['degree_saturating']==8,'boundary unexpectedly safe')
    print('[BLOCK CONTROLS] '+json.dumps(controls),flush=True)
    print('[BLOCK BOUNDARY] '+json.dumps(boundary),flush=True)
    return rows,unresolved,controls,boundary

if __name__=='__main__': run()

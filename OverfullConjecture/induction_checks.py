"""R12 exact component-aware induction tests; read-only, standard library."""
import json
from itertools import combinations
from critical_checks import ROOT, check, checked_coloring, degrees
from overfull_checks import overfull_witness, verify_coloring
from oddset_checks import matchings


def components(n, edges):
    adj = [set() for _ in range(n)]
    for u,v in edges:
        adj[u].add(v); adj[v].add(u)
    remaining = set(range(n))
    while remaining:
        root = min(remaining); stack = [root]; seen = {root}
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    seen.add(v); stack.append(v)
        remaining -= seen
        yield sorted(seen)


def run():
    atlas = json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    rows=[]; boundary=None
    for n in range(2,9):
        masks = atlas[str(n)] if n<8 else json.loads((ROOT/'results/order8_candidates.json').read_text(encoding='utf-8'))
        pairs = list(combinations(range(n),2))
        row=dict(n=n,eligible_nonoverfull=0,matching_candidates=0,whole_graph_steps=0,component_steps=0,component_only_steps=0,graphs_with_component_step=0,graphs_without_tested_component_step=0,extension_witnesses=0)
        for mask in masks:
            edges=[e for j,e in enumerate(pairs) if mask>>j&1]
            k=max(degrees(n,edges),default=0)
            if 3*k<=n or overfull_witness(n,edges,k) is not None: continue
            c=checked_coloring(n,edges,k)
            check(c is not None,'Eligible graph has no coloring')
            row['eligible_nonoverfull']+=1
            # At order eight, test validated color classes, not all matchings.
            choices = matchings(n,edges) if n<=7 else (tuple(e for e,a in zip(edges,c) if a==i) for i in range(k))
            found=False
            for M in choices:
                row['matching_candidates']+=1
                removed=set(M); used=set()
                for u,v in M:
                    check(u not in used and v not in used and (u,v) in edges,'Not a subgraph matching')
                    used.update((u,v))
                rem=[e for e in edges if e not in removed]; l=k-1
                d=max(degrees(n,rem),default=0)
                if d>l or overfull_witness(n,rem,l) is not None: continue
                whole = d<l or n<3*d or d<=1
                parts=[]
                for vertices in components(n,rem):
                    index={v:i for i,v in enumerate(vertices)}
                    es=[(index[u],index[v]) for u,v in rem if u in index and v in index]
                    dc=max(degrees(len(vertices),es),default=0)
                    parts.append((vertices,es,dc))
                good=all(dc<l or len(vertices)<3*dc or dc<=1 for vertices,es,dc in parts)
                if whole: row['whole_graph_steps']+=1
                if not good: continue
                row['component_steps']+=1; found=True
                if not whole: row['component_only_steps']+=1
                assignment={e:l for e in M}
                for vertices,es,dc in parts:
                    col=checked_coloring(len(vertices),es,l)
                    check(col is not None,'Component premise failed to yield residual coloring')
                    assignment.update({(vertices[u],vertices[v]):a for (u,v),a in zip(es,col)})
                check(len(assignment)==len(edges) and verify_coloring(n,edges,k,[assignment[e] for e in edges]),'Matching extension failed')
                row['extension_witnesses']+=1
            if found: row['graphs_with_component_step']+=1
            else:
                row['graphs_without_tested_component_step']+=1
                if boundary is None: boundary=dict(n=n,k=k,edges=[list(e) for e in edges])
        rows.append(row); print('[INDUCTION] '+json.dumps(row),flush=True)
    print('[INDUCTION LIMIT] '+json.dumps(boundary),flush=True)
    return rows,boundary

if __name__=='__main__': run()

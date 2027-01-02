"""OpenAI Codex. Additional exact opposite-axis corner moments."""
from paired_corner import both,rowgroups,subgraphs,Counter

def run():
    hist=Counter()
    seen=set()
    for i,exc,ordinary,duals,labels,key in rowgroups():
        groups=subgraphs(labels,key)
        hist[i,'lists']+=1
        for dual in duals:
            for edges in groups:
                seen.add((i,exc,ordinary,dual,edges))
        if any(both(exc,ordinary,d,e) for d in duals for e in groups):
            hist[i,'kept']+=1
    types=Counter()
    for i,exc,ordinary,d,e in seen:
        accepted=both(exc,ordinary,d,e)
        hist[i,'tests']+=1
        hist[i,'nonempty']+=int(bool(accepted))
        hist[i,'both']+=len(accepted)
        for X,cols,edges,rows in accepted:
            types[i,d[1].count(1),d[1].count(5),d[1].count(7)]+=1
    print(hist,types)

if __name__=='__main__':run()

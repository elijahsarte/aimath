"""OpenAI Codex. Allow local supports which leave additional edges free."""
from edge_table import read,SCALE,Q
from mask_table import read as local_prices
from forest_opt import optimum,direct
from log_cap import cap


def relax(local):
    prices={}
    witness={}
    for u,row in local.items():
        prices[u]={}
        witness[u]={}
        for hits in row:
            layout=max((t for t in row if hits<=t),key=row.get)
            witness[u][hits]=layout
            prices[u][hits]=row[layout]
    return prices,witness


def solve():
    edges={k:int(v*SCALE) for k,v in read().items()}
    local=local_prices()
    prices,witness=relax(local)
    best,chosen=optimum(edges,prices)
    before=direct(edges,local,chosen)
    total=sum(edges[e] for e in chosen)
    changes=0
    for u,row in local.items():
        hits=frozenset(v for e in chosen if u in e for v in e if v!=u)
        layout=witness[u][hits]
        assert hits<=layout
        total+=row[layout]
        changes+=int(row[layout]>row[hits])
    assert best==total and before<=total
    gain=Q('.000009876247806')+Q('.000000000227436')+Q(total,SCALE)
    print(len(chosen),changes,float(Q(total-before,SCALE)),float(gain),float(cap(gain)))
    assert changes==0 and len(chosen)==522 and cap(gain)<Q('.471856237664')
    return gain


if __name__=='__main__':
    assert __debug__
    solve()

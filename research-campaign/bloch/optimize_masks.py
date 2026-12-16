"""OpenAI Codex. Independent final summation on the two exact price tables."""
from edge_table import read,SCALE,Q
from mask_table import read as local_prices
from forest_opt import optimum,direct
from log_cap import cap

def solve():
    prices=read()
    edges={k:int(v*SCALE) for k,v in prices.items()}
    assert all(Q(v,SCALE)==prices[k] for k,v in edges.items())
    local=local_prices()
    best,chosen=optimum(edges,local)
    assert direct(edges,local,chosen)==best
    total=Q(best,SCALE)
    gain=Q('.000009876247806')+Q('.000000000227436')+total
    print(len(edges),len(chosen),float(total),float(gain),float(cap(gain)))
    assert len(chosen)==522 and total>Q('.000001601083569')
    assert gain>Q('.000011477558811') and cap(gain)<Q('.471856237664')
    print('omitted indices',[i for i,p in enumerate(sorted(edges)) if p not in chosen])
    return chosen,total,gain

if __name__=='__main__':
    assert __debug__
    solve()

"""OpenAI Codex. Reconcile R87 and the last two complete R82 replays."""
import json
import sys
from remaining_blocks import core, prepare

# Blocks, graphs, labeled, ordered, masks, verified colorings
ROWS = (
    (410,8529229,158130842240,14043680,737,2021815),
    (367,7123065,127580315520,12425280,670,1621787),
)

def check(full=False):
    assert __debug__
    prior=json.loads((core.ROOT/'results/R87.json').read_text())['cover']
    census=json.loads((core.ROOT/'results/R82.json').read_text())['census']
    assert len(census)==len({str(row['low']) for row in census})==7
    assert prior['r82_profile']==[3,3,4,4,4]
    for i,row in enumerate(ROWS):
        info,ledger,ranked=prepare(i)
        assert (len(ranked),info['graphs'],info['labeled'],info['ordered'],
                info['masks'],sum(b['orbits'] for _,b in ranked))==row
        assert ledger['graph_orbits']==row[-1]
        if full:
            from fast_remaining import replay
            replay(i,0,len(ranked))
    added=sum(row[1] for row in ROWS)
    total=prior['r87_profile_graphs']+added
    assert total==prior['r82_total_graphs']==sum(r['graphs'] for r in census)==36583088
    assert prior['graphs']==prior['covered_colorable']
    assert prior['graphs']+added==78687196
    assert prior['covered']+1==20 and prior['required']==29
    print('PASS', 'replay' if full else 'census only',total,prior['graphs']+added)

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--replay'])
    check(bool(sys.argv[1:]))

"""OpenAI Codex. Exact continuation of the R82 profile after R87."""
import argparse
import contextlib
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'OverfullConjecture'))
import quintic_r87_checks as core


def prepare(index):
    base = json.loads((core.ROOT/'results/R82.json').read_text())
    prior = json.loads((core.ROOT/'results/R87.json').read_text())['cover']
    done = {tuple(map(tuple,prior[f'r{i}_low'])) for i in (83,85,86,87)}
    done.update(tuple(map(tuple,x['low'])) for x in base['rows'])
    rest = [x for x in base['census'] if tuple(map(tuple,x['low'])) not in done]
    assert len(rest)==2 and len(done)==5 and prior['r84_triangle_complete']
    assert all(prior[f'r{i}_complete'] for i in (85,86,87))
    assert sum(x['graphs'] for x in rest)+prior['r87_profile_graphs']==prior['r82_total_graphs']
    row = rest[index]
    core.LOW = tuple(map(tuple,row['low']))
    core.BLOCKS = row['incidence_orbits']
    _,info,ledger,ranked = core.prepare()
    assert ledger==row and len(ranked)==core.BLOCKS
    return info,ledger,ranked


def run(index,start,stop):
    assert __debug__
    info,ledger,ranked = prepare(index)
    assert 0 <= start < stop <= len(ranked)
    totals = core.Counter()
    for i in range(start,stop):
        (seed,orb),b = ranked[i]
        with contextlib.redirect_stdout(None):
            row = core.block(seed,orb,b)
        mult = core.factorial(len(seed))//core.prod(core.factorial(t) for t in core.Counter(seed).values())
        count = core.degree_count(tuple(sorted(5-x.bit_count() for x in seed)))
        assert row['seed']==list(seed) and row['burnside']==b and row['masks']==len(orb)
        assert row['colorings']==b['orbits']==row['matching']+row['legacy']+row['exact']
        assert (row['graphs'],row['labeled'],row['ordered'])==(len(orb)*count,len(orb)*count*mult,len(orb)*mult)
        totals.update({k:row[k] for k in ('graphs','labeled','ordered','masks','colorings')})
        if (i+1)%10==0:
            print(i+1,dict(totals),flush=True)
    if start==0 and stop==len(ranked):
        assert all(totals[k]==info[k] for k in ('graphs','labeled','ordered','masks'))
        assert totals['colorings']==ledger['graph_orbits']
    print('PASS',core.LOW,start,stop,dict(totals),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('index',type=int,choices=(0,1))
    parser.add_argument('start',type=int)
    parser.add_argument('stop',type=int)
    args=parser.parse_args()
    run(args.index,args.start,args.stop)

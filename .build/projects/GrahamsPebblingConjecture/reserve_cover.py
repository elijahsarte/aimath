"""Compress the root-nine reserve certificates by support and symmetry."""
import json
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
from antipode_trees import distances, square, square_action, replay_residuals

HERE = Path(__file__).resolve().parent
ROOT = 9
APEX, = [v for v,d in distances(square(0,0),ROOT).items() if d == 6]
GROUP = [p for p in square_action()[2] if p[ROOT] == ROOT]


def need(plan):
    stock = [0]*64
    stock[ROOT] = 1
    for move in reversed(plan):
        x,y = divmod(move,64)
        stock[y] = max(0,stock[y]-1)
        stock[x] += 2
    if stock[APEX] > 38:
        raise ValueError("Over budget")
    stock[APEX] = 0
    if max(stock)>1:
        raise ValueError("Repeated mark")
    return tuple(i for i,n in enumerate(stock) if n)


def incidence(masks):
    return [sum(1<<i for i,m in enumerate(masks) if m>>x&1) for x in range(64)]


def images(plan,columns,full):
    sites = need(plan)
    for perm in GROUP:
        covered = full
        for x in sites:
            covered &= columns[perm[x]]
        if covered:
            yield covered,perm


def compress(plans):
    masks = list(map(int,plans))
    columns = incidence(masks)
    full = remaining = (1<<len(masks))-1
    candidates = {}
    for plan in sorted(set(map(tuple,plans.values()))):
        cover = 0
        for bits,_ in images(plan,columns,full):
            cover |= bits
        candidates[cover] = plan
    selected = []
    for cover in sorted(candidates,key=int.bit_count,reverse=True):
        if remaining & cover:
            selected.append(candidates[cover])
            remaining &= ~cover
    if remaining:
        raise ValueError("Incomplete cover")
    return selected


def expand(masks,cert):
    columns = incidence(masks)
    remaining = (1<<len(masks))-1
    plans = {}
    for plan in cert:
        for bits,p in images(plan,columns,remaining):
            bits &= remaining
            moves = [64*p[m//64]+p[m%64] for m in plan]
            remaining ^= bits
            while bits:
                bit = bits & -bits
                plans[str(masks[bit.bit_length()-1])] = moves
                bits ^= bit
    return plans


def declarations(cert):
    result = ["import LemkeReplay"]
    for moves in cert:
        stock = [(APEX, 38)] + [(x, 1) for x in need(moves)]
        dag = TopologicalSorter()
        for code in moves:
            dag.add(code % 64, code // 64)
        rank = {v: i for i, v in enumerate(dag.static_order())}
        batch = [(a//64, a%64, b) for a,b in sorted(Counter(moves).items(),
                 key=lambda item: rank[item[0]//64])]
        result.append(f"example : Pebbling.lemkePlanAccepts {ROOT} {stock} {batch} = true := by decide")
    return "\n".join(result)+"\n"


def check():
    masks,cert = json.loads((HERE/'reserve9_prefix.json').read_text())
    if len(set(masks)) != 10000:
        raise ValueError("Prefix size")
    plans = expand(masks,cert)
    replay_residuals([f"residual {m}" for m in masks],ROOT,26,13,plans)
    print(len(cert),"templates independently replayed on",len(plans),"stocks")


if __name__ == '__main__':
    check()

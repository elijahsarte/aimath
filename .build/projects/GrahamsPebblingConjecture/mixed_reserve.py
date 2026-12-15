"""Reserve 38 for thirteen marks at the mixed diameter-six targets."""
from collections import Counter
from graphlib import TopologicalSorter
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from antipode_trees import build, distances, instance, replay_residuals, square

HERE = Path(__file__).resolve().parent
ROOT = 12
EXPECTED = (31589430, 97439393, 666504, 1148)


def validate(output):
    *lines, totals = output.splitlines()
    tag, *counts = totals.split()
    if tag != "total" or tuple(map(int, counts)) != EXPECTED or len(lines) != EXPECTED[-1]:
        raise ValueError(("Incomplete mixed census", totals))
    plans = json.loads((HERE / "mixed_plans.json").read_text(encoding="utf-8"))
    replay_residuals(lines, ROOT, 26, 13, plans)
    graph = square(0, 0)
    swap = [8*(v % 8)+v//8 for v in range(64)]
    if swap[ROOT] != 33 or sorted(swap) != list(range(64)) or any(
            swap[w] not in graph[swap[v]] for v in range(64) for w in graph[v]):
        raise ValueError("Invalid coordinate exchange")
    print("Mixed roots", ROOT, swap[ROOT], "reserve 38", totals)
    return plans


def declarations(plans):
    depth = distances(square(0, 0), ROOT)
    source, = [v for v in depth if depth[v] == 6]
    result = ["import LemkeReplay"]
    for raw, moves in plans.items():
        stock = [(source, 38)] + [(x, 1) for x in range(64) if int(raw) >> x & 1]
        dag = TopologicalSorter()
        for code in moves:
            dag.add(code % 64, code // 64)
        rank = {v: i for i, v in enumerate(dag.static_order())}
        batch = [(a//64, a%64, b) for a,b in sorted(Counter(moves).items(),
                 key=lambda item: rank[item[0]//64])]
        result.append(f"example : Pebbling.lemkePlanAccepts {ROOT} {stock} {batch} = true := by decide")
    if len(result) != EXPECTED[-1]+1:
        raise ValueError("Incomplete mixed replay")
    return "\n".join(result)+"\n"


def verify():
    with TemporaryDirectory(dir=HERE) as tmp:
        binary = Path(tmp) / "trees"
        build(binary)
        output = run([str(binary)], input=instance(ROOT, 26, 13), text=True,
                     capture_output=True, check=True).stdout
        return declarations(validate(output))


if __name__ == "__main__":
    verify()

"""Exact minimum source costs on all archived thirteen-mark residuals."""
from collections import Counter
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from antipode_trees import replay_residuals
from height_cuts import distances, square

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "9/24": {30: 13, 32: 23, 34: 88, 36: 120, 38: 27},
    "12/24": {30: 1, 32: 2, 34: 11, 36: 1},
    "36/26": {28: 4, 30: 8, 32: 7, 34: 4},
}


def price(binary, graph, source, root, mask):
    marks = [v for v in range(64) if mask >> v & 1]
    if len(marks) != 13 or source in marks or root in marks or not 0 < mask < 2**64:
        raise ValueError(mask)
    rows = [[source, root], marks, *[[len(row), *row] for row in graph]]
    data = "\n".join(" ".join(map(str, row)) for row in rows) + "\n"
    out = run([str(binary)], input=data, text=True, capture_output=True, check=True)
    count, cost, *moves = map(int, out.stdout.split())
    if count != 3**13 or not 0 < cost <= 64:
        raise ValueError((mask, count, cost))
    replay_residuals([f"residual {mask}"], root, 64-cost, 13, {str(mask): moves})
    return cost, moves


def census():
    plans = json.loads((HERE / "antipode_plans.json").read_text(encoding="utf-8"))
    graph = square(0, 0)
    with TemporaryDirectory(dir=HERE) as folder:
        binary = Path(folder) / "reserve"
        run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
             str(HERE / "reserve_price.cpp"), "-o", str(binary)], check=True)
        for key, expected in EXPECTED.items():
            root = int(key.split("/")[0])
            source, = [v for v, d in distances(graph, root).items() if d == 6]
            costs = Counter(price(binary, graph, source, root, int(mask))[0]
                            for mask in plans[key])
            if costs != expected:
                raise ValueError((key, costs))
            print(key, sorted(costs.items()), flush=True)


if __name__ == "__main__":
    census()

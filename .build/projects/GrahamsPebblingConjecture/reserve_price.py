"""Sharp reserve for the exceptional thirteen-site placement at (2,2)."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from height_cuts import distances, square

HERE = Path(__file__).resolve().parent
ROOT, SOURCE = 9, 36
MASK = 5832250475075862528


def verify_reserve():
    graph = square(0, 0)
    depth = distances(graph, ROOT)
    marks = [v for v in range(64) if MASK >> v & 1]
    if len(marks) != 13 or ROOT in marks or SOURCE in marks or depth[SOURCE] != 6:
        raise ValueError("Invalid reserve data")
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "prices"
        run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
             str(HERE / "reserve_price.cpp"), "-o", str(binary)], check=True)
        for lateral, expected in ((True, 38), (False, 42)):
            allowed = [[u for u in row if lateral or depth[u] != depth[v]]
                       for v, row in enumerate(graph)]
            rows = [[SOURCE, ROOT], marks, *[[len(row), *row] for row in allowed]]
            data = "\n".join(" ".join(map(str, row)) for row in rows)+"\n"
            result = run([str(binary)], text=True, input=data, capture_output=True, check=True)
            count, price, *moves = map(int, result.stdout.split())
            if count != 3**13 or price != expected:
                raise ValueError(("Unexpected minimum", lateral, count, price))
            stock = [(MASK >> v) & 1 for v in range(64)]
            stock[SOURCE] = price
            for code in moves:
                x, y = divmod(code, 64)
                if not 0 <= x < 64 or y not in allowed[x] or stock[x] < 2:
                    raise ValueError(("Invalid purchase", x, y))
                stock[x] -= 2
                stock[y] += 1
            if not stock[ROOT]:
                raise ValueError("Incomplete route")
            print("Lateral edges", lateral, "splits", count, "reserve", price, "moves", len(moves))


if __name__ == "__main__":
    verify_reserve()

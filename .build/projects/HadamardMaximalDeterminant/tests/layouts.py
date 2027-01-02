"""Rebuild residual Gram graphs and moment projections from the case descriptions."""
from ast import literal_eval
from pathlib import Path


def layout(name, case, ids):
    shape, tail, _ = case
    groups = []
    cliques = []
    offset = 0

    def block(size):
        nonlocal offset
        rows = list(range(offset, offset + size))
        offset += size
        return rows

    def satellites(sizes, hub):
        buckets = {}
        for size in sizes:
            rows = block(size)
            cliques.append(hub + rows)
            buckets.setdefault(size, []).extend(rows)
        groups.extend(buckets[k] for k in sorted(buckets))

    if name == "forest":
        for size, petals in shape:
            hub = block(size)
            groups.append(hub)
            satellites(petals, hub)
        satellites(tail, [])
    else:
        assert name == "path_blocks"
        satellites(tail, [])
        path = [block(size) for size in shape]
        groups = path + groups
        cliques.extend(a + b for a, b in zip(path, path[1:]))
    assert sorted(sum(groups, [])) == list(range(23))
    adj = [sorted({j for c in cliques if i in c for j in c if i != j})
           for i in range(23)]
    pairs = [(a, b) for i, a in enumerate(groups) for b in groups[:i+1]]
    assert all(1 <= k <= len(pairs) for k in ids)
    return adj, [pairs[k-1] for k in ids]


def render(source):
    entries = []
    lines = iter(source.split("def residual : List Cut := [")[1].splitlines())
    for line in lines:
        if not line.startswith("  -- "):
            continue
        name, desc = line[5:].split(" ", 1)
        case, ids = map(literal_eval, desc.split(", moments "))
        adj, pairs = layout(name, case, ids)
        next(lines)  # weights
        target = literal_eval(next(lines).strip().rstrip(","))
        # Start with -J + 24I and count directed edges in each rectangle.
        assert target == [24*len(set(a) & set(b)) - len(a)*len(b)
                          + 4*sum(len(set(adj[i]) & set(b)) for i in a)
                          for a, b in pairs]
        entries.append(f"  \u27e8{adj},\n     {pairs}\u27e9")
    assert len(entries) == 8
    return "def layouts : List Layout := [\n" + ",\n".join(entries) + "]"


if __name__ == "__main__":
    import sys
    path = Path(__file__).resolve().parents[4] / "HadamardMaximalDeterminant/Auxiliary/Bounds/Forest.lean"
    source = path.read_text(encoding="utf-8")
    result = render(source)
    if "--lean" in sys.argv:
        print(result)
    else:
        assert result in source
        print("Verified eight Gram graphs and projections")

"""OpenAI Codex. Delete whole column options by global Gram consistency."""
from itertools import combinations_with_replacement, product
from time import monotonic

from collision import cross
from lift28 import check
from joint_crossgram import bitset_values, support_bitset_sum, obstruction_for_block


def supported(values, count, allowed):
    """Fix one column, then sum count-1 freely repeated copies from values."""
    assert count >= 1
    rest = bitset_values(support_bitset_sum(values, count-1))
    return {p for p in values if any(p+r in allowed for r in rest)}


def audit():
    for vals in ((-2, 1, 2), (0,), (-3, 3), (-1, 0, 2)):
        for n in range(1, 5):
            choices = list(product(vals, repeat=n))
            for t in range(-13, 14):
                assert supported(vals, n, {t}) == {
                    row[0] for row in choices if sum(row) == t}


def add(x, y):
    return {u+v for u in x for v in y}


def prune(a, b, cols, rows):
    _, sizes, links = a
    widths = b[1]
    assert len(cols) == len(widths) and len(rows) == len(sizes)
    for i, h in combinations_with_replacement(range(len(sizes)), 2):
        target = 4*links[i][h] - sizes[i]*sizes[h] + (24*sizes[i] if i == h else 0)
        domains = []
        prefix = [{0}]
        for j in range(len(widths)):
            left, right = obstruction_for_block(a, b, cols, rows, i, h, j)
            dom = set(bitset_values(left)).intersection(bitset_values(right))
            domains.append(dom)
            prefix.append(add(prefix[-1], dom))
        if target not in prefix[-1]:
            return (i, h, 'empty total')
        suffix = {0}
        for j in reversed(range(len(widths))):
            others = add(prefix[j], suffix)
            allowed = {t for t in domains[j] if target-t in others}
            values = {v[i]*v[h] for v in cols[j]}
            valid = supported(values, widths[j], allowed)
            assert valid
            if valid != values:
                cols[j] = [v for v in cols[j] if v[i]*v[h] in valid]
            suffix = add(domains[j], suffix)
    return None


def size(side):
    return sum(map(len, side))


def solve(a, b):
    cols, rows = check(a, b), check(b, a)
    assert cols and rows and all(cols) and all(rows)
    counts = [(size(cols), size(rows))]
    while True:
        failure = prune(a, b, cols, rows)
        if failure:
            return counts, ('forward', failure)
        failure = prune(b, a, rows, cols)
        if failure:
            return counts, ('reverse', failure)
        current = (size(cols), size(rows))
        if current == counts[-1]:
            return counts, None
        assert sum(current) < sum(counts[-1])
        counts.append(current)


def main():
    start = monotonic()
    audit()
    before = after = changed = untouched = 0
    failures = []
    rounds = []
    for index, (a,b) in enumerate(cross()):
        counts, failure = solve(a,b)
        if failure:
            failures.append((index, failure))
        else:
            before += sum(counts[0])
            after += sum(counts[-1])
            changed += int(len(counts)>1)
            untouched += int(len(counts)==1)
            rounds.append(len(counts)-1)
        print(index, counts, failure, flush=True)
    assert changed + untouched + len(failures) == 54
    print(dict(before=before, after=after, changed=changed, untouched=untouched,
               failures=failures, rounds=rounds, seconds=round(monotonic()-start, 2)))


if __name__ == '__main__':
    main()

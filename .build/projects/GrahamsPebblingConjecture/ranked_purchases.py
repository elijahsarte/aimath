"""Bound a distinguished source by counting the best packet discounts."""

from collections import Counter


def append_ranked_purchases(formula, stocks, distance, root, apex, least, meetings=None):
    """Forbid direct and discounted packets selected up to a meeting's demand."""
    spend = stocks[apex]
    most = len(spend) - 1
    if not 1 <= least <= most:
        raise ValueError("The distinguished source needs a known positive stock")
    price = 1 << distance[apex][root]
    gap = (price - least + 1) // 2
    if gap <= 0:
        formula.add(-spend[least])
        return
    if meetings is None:
        meetings = range(len(stocks))
    threshold_cache = {}
    for meet in meetings:
        if meet == apex or distance[apex][meet] + distance[meet][root] != distance[apex][root]:
            continue
        demand = 1 << distance[meet][root]
        normal_price = 1 << distance[apex][meet]
        # Apart from the distinguished source, every purchase costs an even
        # number of its pebbles. Count savings in units of two.
        best = Counter()
        for level in range(2, min(normal_price, 2 * gap) + 1, 2):
            inputs = []
            for donor, row in enumerate(stocks):
                if donor == apex:
                    continue
                full = 1 << distance[donor][meet]
                unit = 1 << distance[apex][donor]
                discount = (normal_price - level) // unit
                for packet in range(1, demand + 1):
                    threshold = packet * full - discount
                    if threshold >= len(row):
                        break
                    inputs.append(row[threshold])
            if not inputs:
                break
            best[tuple(inputs)] += 1

        scores = []
        for inputs, repeats in best.items():
            cap = min(demand, gap, len(inputs))
            key = inputs, cap
            if key not in threshold_cache:
                counted = inputs if len(inputs) == 1 else formula.count_thresholds(inputs, cap)
                threshold_cache[key] = counted
            scores.extend(threshold_cache[key] * repeats)
        if not scores:
            continue
        sums = formula.count_thresholds(scores, gap)
        for count in range(least, min(most, price) + 1):
            saving = (price - count + 1) // 2
            if saving == 0:
                formula.add(-spend[count])
            elif saving <= len(sums):
                formula.add(-spend[count], -sums[saving - 1])

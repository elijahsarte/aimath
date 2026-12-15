"""Joint center and conditional threshold choice using all 256 sample duals."""
from angular_shift import Q, THRESHOLD, s, constants, valid, shifted_samples
from center import optimum, reprice, floor_data


def samples():
    before = floor_data()
    rows = shifted_samples()
    assert len(before) == len(rows)
    assert all(x >= y and w == v for (x,w),(y,v) in zip(rows,before))
    return rows


if __name__=="__main__":
    rows = samples()
    limits = [constants(i) for i in range(len(rows))]
    for target in map(Q, [".448565", ".44858", ".4486"]):
        threshold, offset = optimum(rows, limits, target)
        print('radius', target, 'threshold', threshold, 'offset', float(offset), flush=True)
    target, threshold, margin = Q('.4486'), Q('.44860164'), Q('.0528665')
    assert s.C0 == (Q(0),Q('.151'))
    assert valid(reprice(rows,margin),limits,target,threshold)
    print("Fixed target center", s.C0[1]-margin, "threshold", threshold, flush=True)

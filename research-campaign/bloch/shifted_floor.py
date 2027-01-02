"""Short interpolation test using only the inherited revision 56 sample floor."""
from angular_shift import Q, THRESHOLD, read, s, constants, valid


def floor_test():
    data = read("shifted_circle52.json")
    rows = data["records"]
    assert __debug__ and s.GRID == data['grid'] == 64
    assert s.A0[0] == 0 and s.A0[1] > 0 and s.S == Q('.59')
    assert THRESHOLD == Q('.4485705') and s.TARGET == Q('.4486')
    assert [r['i'] for r in rows] == list(range(4*s.GRID))
    floor = s.TARGET + s.curvature() / (8*s.GRID**2)
    values = [(floor, Q(row['lambda'])) for row in rows]
    assert all(l >= 0 for _,l in values)
    limits = [constants(i) for i in range(len(rows))]
    threshold = Q('.448571146')
    assert valid(values, limits, s.TARGET, threshold)
    print('threshold', threshold, 'target', s.TARGET)


if __name__ == "__main__":
    floor_test()

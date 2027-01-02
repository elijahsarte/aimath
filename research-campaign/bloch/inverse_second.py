"""OpenAI Codex. One-sided projection curvature from eleven derivative samples."""
from inverse_slope_disks import verify,Q

ROWS=(964456,830556,0,-158733,0,812908,135259,-75616,110043,812908,-135259,
      -75616,-110043,719957,262023,41086,185601,719957,-262023,41086,-185601,
      546500,393317,137358,78546,546500,-393317,137358,-78546,276715,428770,
      149815,32721,276715,-428770,149815,-32721,130024,685362,444,200,
      130024,-685362,444,-200)


def bound():
    result=verify(ROWS,degree=2)
    assert result<Q('1.769')
    return result


if __name__=='__main__':
    bound()

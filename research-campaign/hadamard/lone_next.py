"""Additional lone-seven threshold certificates, cumulative above 668 million."""
from lone_bands import run

EXPECTED=[
    (669,{0:775,1:16930,2:10906,3:695,4:2},[
        (1,2785148928000000,3),(1,2785856716800000,19),
        (1,2788884480000000,4),(1,2791833600000000,8),
        (1,2793472000000000,2),(2,2785856716800000,9),
        (2,2791519027200000,2)]),
]

if __name__=='__main__':
    assert list(run(668,[row[0] for row in EXPECTED]))==EXPECTED

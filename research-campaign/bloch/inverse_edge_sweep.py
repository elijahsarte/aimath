"""OpenAI Codex. Include the two residual cells at .45201."""
from inverse_edge_452 import (Q,interior,outer,extend,advance,SPLIT)
from inverse_edge_five import floor

LEVEL=Q('.45201')


def check():
    assert __debug__ and LEVEL<SPLIT
    p=interior()
    assert outer(p)>LEVEL
    extend(advance(p))
    floor(p,LEVEL,count=2)
    print("joint conditional",LEVEL,"antipodal threshold",SPLIT,flush=True)


if __name__=='__main__':
    check()

"""OpenAI Codex. Send flows through untargeted gateway spares."""
from five_mixed import resolve

def verify():
    direct=((0,),(0,),(1,),(1,),(2,),(2,3))
    for a,b in [(1,0),(2,2)]:
        rows=(0,0,1,1,2,2,a,3,a,3,b,3,b,3,0,1,-1,-1)
        result=resolve(direct,rows,True)
        assert result==(None,1)
        print(result)

if __name__=='__main__':
    assert __debug__
    verify()

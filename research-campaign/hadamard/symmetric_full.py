"""Complete reverse-clone exclusion of a nonuniform symmetric cross."""
from disjoint_reverse import data,RECORD,verify

if __name__=='__main__':
    assert 69*(529-69)**22<22**22*RECORD**2
    key=(-1,3,-1,3)
    counts=verify(key,dict(data())[key])
    assert counts=={0:2097,1:9020,2:3252,3:31}
    print(counts)

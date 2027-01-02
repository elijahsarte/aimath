"""Nonuniform symmetric cross products at one inverse clone."""
from disjoint_level import RECORD,data,verify

if __name__=='__main__':
    assert 69*(529-69)**22<22**22*RECORD**2
    key=(-1,3,-1,3)
    result=verify(key,dict(data())[key])
    assert result==(11298,1,[(2782081843200000,2)])
    print(key,result)

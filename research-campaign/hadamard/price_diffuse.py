"""OpenAI Codex. Reprice stars by equalizing endpoint cost differences."""
from price_diagonal import build_diagonal,TemporaryDirectory,ctypes,replay

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=build_diagonal(tmp,True).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        codes=[]
        def collect(*args):
            t=test(*args)
            codes.append(t)
            return t
        before,after=replay(collect,14,(20,21))
        assert len(before)==2432
        it=iter(codes)
        baseline,middle=replay(lambda *args:0 if (t:=next(it))==21 else t,14,(20,))
        assert baseline==before and next(it,None) is None and after<=middle
        print('diagonal',sorted(before-middle),'diffuse',sorted(middle-after))

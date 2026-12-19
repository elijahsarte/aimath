"""OpenAI Codex. Replay all pricing through domain propagation on profile nine."""
from price_domains import compile_domains,TemporaryDirectory,ctypes,replay

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        test=compile_domains(tmp).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,9,tuple(range(14,27)))
        assert len(before)==9643
        print('extra',len(before-after))

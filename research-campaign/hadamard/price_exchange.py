"""OpenAI Codex. Improve trial coordinates using explicit frontier witnesses."""
from price_frontier import TemporaryDirectory,build,ctypes,replay

def main():
    assert __debug__
    with TemporaryDirectory()as tmp:
        test=build(tmp,True).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(15,16))
        assert len(before)==2479
        from price_exchange_cross import exchange as expected
        assert before-after==expected
        print('exclusions',sorted(before-after))

if __name__=='__main__':main()

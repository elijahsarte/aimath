"""OpenAI Codex. Optional matching proposals with unchanged Python verification."""
import ctypes
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import FunctionType
from remaining_blocks import core,run


def replay(index,start,stop):
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'hint.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-fPIC','-shared',
                        str(Path(__file__).with_name('matching_hint.cpp')),'-o',str(lib)],check=True)
        propose=ctypes.CDLL(str(lib)).propose
        propose.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.POINTER(ctypes.c_uint8)]
        propose.restype=ctypes.c_int
        counts=[0,0]

        def matching(n,edges,k):
            assert n==13 and k==5
            out=(ctypes.c_uint8*len(edges))()
            raw=bytes(x for e in edges for x in e)
            assert len(raw)==2*len(edges)
            if propose(len(edges),raw,out):
                result=tuple(out)
                assert core.verify_coloring(n,edges,k,result)
                counts[0]+=1
                return result
            counts[1]+=1
            return core.matching_color(n,edges,k)

        original=core.block
        def checked_block(*args):
            # LOW is set in prepare, so capture the current globals at call time.
            fn=FunctionType(original.__code__,dict(original.__globals__,matching_color=matching))
            return fn(*args)
        try:
            core.block=checked_block
            run(index,start,stop)
        finally:
            core.block=original
        print('checked proposals and fallback calls',counts,flush=True)


if __name__=='__main__':
    import sys
    replay(*map(int,sys.argv[1:]))

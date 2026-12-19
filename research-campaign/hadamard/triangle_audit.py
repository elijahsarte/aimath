"""OpenAI Codex. Independently repeat the completion search without incidence pruning."""
from triangle_fixed import TemporaryDirectory,Path,run,c,callback,scan

def audit(tmp):
    parent=Path(__file__).resolve().parent
    source=(parent/'triangle_search.cpp').read_text()
    start=source.index('        // Each extra triangle')
    stop=source.index('        choose(i,active',start)
    src=Path(tmp)/'unpruned.cpp'
    src.write_text(source[:start]+source[stop:])
    out=Path(tmp)/'audit.so'
    run(['g++','-Wall','-Wextra','-Werror','-std=c++17','-O3','-shared','-fPIC',
         '-I',str(parent),str(src),'-o',str(out)],check=True)
    fn=c.CDLL(str(out)).search
    fn.argtypes=[c.POINTER(c.c_int)]*2+[c.c_int,c.POINTER(c.c_longlong),callback]
    fn.restype=None
    return fn

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        scan(audit(tmp),unpruned=True)

"""OpenAI Codex. Price all assignments at nearest-neighbor contrast trials."""
from price_shift import TemporaryDirectory,Path,subprocess,ctypes,replay

def main():
    assert __debug__
    with TemporaryDirectory()as t:
        old=Path(__file__).resolve().with_name('price_shift.cpp')
        src=Path(t)/'test.cpp'
        s=old.read_text()
        assert s.count('#include "price_plane.hpp"')==s.count('    return 0;')==1
        src.write_text(s.replace('#include "price_plane.hpp"','#include "price_plane.hpp"\n#include "price_tilt.hpp"')
                        .replace('    return 0;','    if(tilt(A,r,d,q,m))return 14;\n    return 0;'))
        dest=Path(t)/'screen.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-DPRICE_PLANE','-I',str(old.parent),'-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        before,after=replay(test,14,(14,))
        print('tilt exclusions',sorted(before-after))

if __name__=='__main__':main()

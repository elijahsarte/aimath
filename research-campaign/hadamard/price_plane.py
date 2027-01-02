"""OpenAI Codex. Projected affine upper-price replay on both open profiles."""
from price_shift import TemporaryDirectory,Path,subprocess,ctypes,replay

def main():
    assert __debug__
    with TemporaryDirectory()as t:
        src=Path(__file__).with_name('price_shift.cpp')
        dest=Path(t)/'screen.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                        '-DPRICE_PLANE','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).amplify
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        for idx in (14,9):replay(test,idx,(12,13))

if __name__=='__main__':main()

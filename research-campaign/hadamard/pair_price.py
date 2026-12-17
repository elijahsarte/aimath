"""OpenAI Codex. Simple-edge dual bounds for the two residual costs."""
from price30 import run,TemporaryDirectory,Path,subprocess,ctypes

if __name__=='__main__':
    with TemporaryDirectory()as t:
        src=Path(__file__).with_suffix('.cpp')
        dest=Path(t)/'pair_price.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        screen=ctypes.CDLL(str(dest)).deep
        screen.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        screen.restype=ctypes.c_int
        run(screen)

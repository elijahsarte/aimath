"""All oriented paths of lower-chain modules through order 23."""
import ctypes as ct
from pathlib import Path
import shutil
import subprocess
import tempfile

from cycle_modules import vertices
from path_modules import direct

I = ct.c_longlong


class Result(ct.Structure):
    _fields_ = [('seen', I), ('bad', I), ('best', I), ('word', I*23)]


def scan(name="paths", result_type=Result):
    rows = []
    offsets = [0]
    for n in range(1, 24):
        offsets.append(len(rows))
        chain = vertices(n)
        assert len(chain) == n and chain == sorted(chain)
        assert all(0 < a <= 6**n and 0 < b <= n*6**(n-1)
                   for a, b, _ in chain)
        rows.extend(chain)
    offsets.append(len(rows))
    pairs = ((I*2)*len(rows))(*[(a, b) for a, b, _ in rows])
    results = ((result_type*24)*24)()
    with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as tmp:
        lib = Path(tmp).resolve() / f"{name}.dll"
        cc = shutil.which('clang') or shutil.which('gcc')
        if not cc:
            prefix = subprocess.check_output(['lean', '--print-prefix'], text=True)
            cc = Path(prefix.strip()) / 'bin' / 'clang.exe'
        subprocess.run([cc, '-O3', '-shared', '-nostdlib', str(Path(__file__).with_name(f"{name}.c")),
                        '-o', str(lib)], check=True)
        dll = ct.CDLL(str(lib))
        error = getattr(dll, name)(pairs, (I*25)(*offsets), results)
        if hasattr(ct, 'windll'):
            import _ctypes
            _ctypes.FreeLibrary(dll._handle)
        assert error == 0, error
    return rows, results


def verify(rows, results):
    from math import comb

    # Each size i has i choices. The length-l generating function is
    # (z/(1-z)^2)^l. Charge skipped words to their first failed prefix.
    def words(n, l):
        return comb(n+l-1, n-l) if l else int(n == 0)

    def live(n, l):
        r = results[n][l]
        return r.seen-r.bad if l else int(n == 0)

    print("length labeled feasible maximum witness (order 23)")
    for l in range(1, 24):
        for n in range(l, 24):
            r = results[n][l]
            assert r.seen == sum(i*live(n-i, l-1) for i in range(1, n-l+2))
            rejected = sum(results[m][j].bad*words(n-m, l-j)
                           for j in range(1, l+1) for m in range(j, n-l+j+1))
            assert live(n, l)+rejected == words(n, l)
            if l < 7:
                continue
            parts = tuple(rows[j][2] for j in r.word[:l])
            assert sum(map(sum, parts)) == n
            d, e, u, t, w = 1, 0, 0, 0, 0
            for j in r.word[:l]:
                a, b, _ = rows[j]
                d, e, u, t, w = (d*a-u*b, e*a+(d-2*t-w)*b,
                                 d*b, (d-t)*b, e*b)
                assert d > 0 and d*w == e*u-t*t
            assert 4*d-e == r.best > 0
            direct(parts, d, e)
            if n == 23:
                print(l, words(n, l), live(n, l), r.best, parts, flush=True)


if __name__ == '__main__':
    verify(*scan())

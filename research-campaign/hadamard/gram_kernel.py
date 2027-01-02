"""OpenAI Codex. Load and independently test the exact C pivot screen."""

import ctypes
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from graphs28 import inv, reduce


class ModularKernel:
    def __init__(self, folder):
        source = Path(__file__).with_suffix(".c")
        library = Path(folder)/"gram_kernel.so"
        subprocess.run(["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                        "-shared", "-fPIC", str(source), "-o", str(library)], check=True)
        self.lib = ctypes.CDLL(str(library))
        self.lib.gram_pivots.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                                        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
        self.lib.gram_pivots.restype = ctypes.c_int
        self.inverse = (ctypes.c_int*len(inv))(*inv)

    def passes(self, edges, sums):
        n = len(edges)
        assert 1 <= n <= 23 and len(sums) == n
        masks = (ctypes.c_uint32*n)(*(sum(1 << v for v in row) for row in edges))
        rhs = (ctypes.c_int*n)(*sums)
        return bool(self.lib.gram_pivots(n, masks, rhs, self.inverse))


def check():
    checked = unresolved = 0
    with TemporaryDirectory(prefix="aimath-hadamard-kernel-") as folder:
        kernel = ModularKernel(folder)
        for n in range(2, 7):
            edges = list(combinations(range(n), 2))
            sums = [3, -1, -5, 7, 3, -1][:n]
            for mask in range(1 << len(edges)):
                graph = [[] for _ in sums]
                for k, (i,j) in enumerate(edges):
                    if (mask >> k) & 1:
                        graph[i].append(j)
                        graph[j].append(i)
                matrix = [[n*((n+1)*(i == j)-1+4*(j in graph[i]))-x*y
                           for j,y in enumerate(sums[:i+1])] for i,x in enumerate(sums)]
                expected = reduce(matrix,n,0)
                assert kernel.passes(graph,sums) == expected
                unresolved += not expected
                checked += 1
    return checked, unresolved


if __name__ == "__main__":
    print(check())

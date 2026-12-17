"""OpenAI Codex. Restartable exact ranges of the two-center star-8 replay."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import islice
from tempfile import TemporaryDirectory

import two_four_low as low
from gram_kernel import ModularKernel


def replay(start, stop, symmetric_bound=False, group_bound=False, forced_rank=False):
    assert 0 <= start < stop <= 3403
    star = next(islice(low.full_stars(27), 8, 9))
    rows, known, q, residual, s, _ = star
    original = low.shapes
    catalog = list(original(27, rows, known, q, residual, s))
    assert len(catalog) == 3403
    digest = sha256(repr(catalog).encode('ascii')).hexdigest()
    assert digest == '8f6979d7c00b4daa1b8a96bf88548dc965962f54e36aa9005aca3c4f653287fd'
    print('catalog', digest, flush=True)

    def selected(m, r, k, q2, res, surplus):
        assert (m,r,k,q2,res,surplus) == (27,rows,known,q,residual,s)
        yield from catalog[start:stop]

    # Reuse every existing filter and kernel exactly, changing only the input range.
    try:
        low.shapes = selected
        with TemporaryDirectory() as folder:
            counts = low.run(27, star_range=(8,9), kernel=ModularKernel(folder),
                             isolate_kernel=True, symmetric_bound=symmetric_bound, group_bound=group_bound, forced_rank=forced_rank)
    finally:
        low.shapes = original
    assert counts['shapes'] == stop-start
    print('star 8',start,stop,digest,dict(counts),flush=True)
    return counts


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('start',type=int)
    parser.add_argument('stop',type=int)
    parser.add_argument('--symmetric-bound',action='store_true')
    parser.add_argument('--group-bound',action='store_true')
    parser.add_argument('--forced-rank',action='store_true')
    args = parser.parse_args()
    replay(args.start,args.stop,args.symmetric_bound,args.group_bound,args.forced_rank)

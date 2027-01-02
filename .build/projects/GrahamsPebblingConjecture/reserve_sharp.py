"""Check the full gap-26 census separately from the target-nine plan cover."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from antipode_trees import replay_residuals
from reserve_cover import declarations, expand, HERE, ROOT
from reserve_extend import census, validate
from reserve_price import verify_reserve


def check(text):
    rows,masks = validate(text)
    _,prefix = json.loads((HERE/'reserve9_prefix.json').read_text())
    suffix = json.loads((HERE/'reserve9_extra.json').read_text())
    plans = expand(masks,prefix+suffix)
    replay_residuals(rows,ROOT,26,13,plans)
    print('Replayed',len(plans),'stocks from',len(prefix),'+',len(suffix),'templates')
    return declarations(suffix)


def verify():
    verify_reserve()
    with TemporaryDirectory(dir=HERE) as folder:
        return check(census(Path(folder)))


if __name__ == '__main__':
    verify()

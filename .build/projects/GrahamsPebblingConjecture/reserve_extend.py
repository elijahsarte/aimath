"""Generate independently replayable reserve certificates for uncapped target 9."""
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from antipode_trees import distances, instance, replay_residuals, square
from reserve_cover import HERE, APEX, ROOT, expand, images, incidence

COUNTS = (46745423,132012343,4831430,20337)


def census(tmp):
    text = (HERE/'antipode_trees.cpp').read_text()
    cap = 'if (failures <= 10000) '
    if text.count(cap) != 1:
        raise ValueError('Residual output cap changed')
    src = tmp/'uncapped.cpp'
    exe = tmp/'uncapped'
    src.write_text(text.replace(cap,''))
    run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    return run([str(exe)],input=instance(ROOT,26,13),text=True,
               capture_output=True,check=True).stdout


def validate(text):
    *rows,total = text.splitlines()
    tag,*counts = total.split()
    if tag != 'total' or tuple(map(int,counts)) != COUNTS or len(rows) != COUNTS[-1]:
        raise ValueError('Incomplete census')
    masks = [int(row.split()[1]) for row in rows]
    if len(set(masks)) != len(rows):
        raise ValueError('Duplicate residual')
    prefix,_ = json.loads((HERE/'reserve9_prefix.json').read_text())
    if masks[:len(prefix)] != prefix:
        raise ValueError('Wrong traversal order')
    return rows,masks


def solvers(tmp):
    src = (HERE/'reserve_price.cpp').read_text()
    if src.count('K = 13') != 1:
        raise ValueError('Unexpected DP size')
    for n in (9,11,13):
        exe = tmp/f'sub{n}'
        code = exe.with_suffix('.cpp')
        code.write_text(src.replace('K = 13',f'K = {n}'))
        run(['g++','-std=c++17','-O3',str(code),'-o',str(exe)],check=True)
        yield n,exe


def purchase(mask,programs):
    g = square(0,0)
    depth = distances(g,ROOT)
    sites = sorted((i for i in range(64) if mask>>i&1),key=depth.get)
    for n,exe in programs:
        data = [[APEX,ROOT],sites[:n],*[[len(row),*row] for row in g]]
        text = ''.join(' '.join(map(str,row))+'\n' for row in data)
        out = run([str(exe)],input=text,text=True,capture_output=True,check=True)
        count,price,*moves = map(int,out.stdout.split())
        if count != 3**n:
            raise ValueError('Wrong state count')
        if price <= 38:
            return moves
    raise ValueError(('Insufficient reserve',mask,price))


def extend(masks,programs,cert):
    columns = incidence(masks)
    missing = (1<<len(masks))-1
    def remove(plan):
        nonlocal missing
        for cover,_ in images(plan,columns,missing):
            missing &= ~cover
    for plan in cert:
        remove(plan)
    print('Uncovered',missing.bit_count(),flush=True)
    while missing:
        i = (missing & -missing).bit_length()-1
        plan = purchase(masks[i],programs)
        remove(plan)
        if missing>>i&1:
            raise ValueError('Plan failed its own support test')
        cert.append(plan)
        if len(cert)%100 == 0:
            print(len(cert),missing.bit_count(),flush=True)
    replay_residuals([f'residual {m}' for m in masks],ROOT,26,13,expand(masks,cert))


def verify():
    with TemporaryDirectory(dir=HERE) as folder:
        tmp = Path(folder)
        rows,masks = validate(census(tmp))
        _,cert = json.loads((HERE/'reserve9_prefix.json').read_text())
        extend(masks,list(solvers(tmp)),cert)
        replay_residuals(rows,ROOT,26,13,expand(masks,cert))
        return cert


if __name__ == '__main__':
    print(len(verify()))

"""Control-flow regressions with mock Lake responses; no actual Lean compilation."""
import sys
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_build as v


def scenario(responses, threads=2, recovery=False):
    calls=[]
    def run(args, strict=False):
        assert strict
        calls.append((args, v.ENV['LEAN_NUM_THREADS']))
        result=responses.pop(0)
        if isinstance(result, Exception): raise result
        return result
    with patch.object(v,'run',side_effect=run), patch.object(v,'emit'), \
         patch.object(v,'snapshot_modules',return_value={}), \
         patch.object(v,'sequential_recovery',return_value='recovered') as fallback:
        try:
            result=v.build_project('lake',{},threads,recovery)
        except v.BuildFailure as exc:
            result=exc
        return calls,result,fallback.call_count

mem=v.BuildFailure('resource','error: memory allocation failed',1)
proof=v.BuildFailure('proof','error: unsolved goals',1)
warn=v.BuildFailure('warning','warning: unused variable',0)
build=['lake','build','Hadamard']
assert scenario(['OK'])==([(build,'2')],'OK',0)
assert scenario(['OK'],4)==([(build,'4')],'OK',0)
assert scenario([proof])==([(build,'2')],proof,0)
assert scenario([warn])==([(build,'2')],warn,0)
assert scenario([mem,'OK'])==([(build,'2'),(build,'1')],'OK',0)
assert scenario([mem,proof])==([(build,'2'),(build,'1')],proof,0)
assert scenario([mem,mem])==([(build,'2'),(build,'1')],'recovered',1)
assert scenario([mem],1)==([(build,'1')],'recovered',1)
assert scenario([],recovery=True)==([],'recovered',1)
assert v.validate_audit("'Hadamard.x' depends on axioms: [propext, Classical.choice, Quot.sound]",['Hadamard.x'])==[]
assert v.validate_audit('', ['Hadamard.x'])==['Hadamard.x']
try:
    v.validate_audit("'Hadamard.x' depends on axioms: [sorryAx]",['Hadamard.x'])
except RuntimeError: pass
else: raise AssertionError('forbidden axiom accepted')
try:
    v.validate_audit("'Hadamard.x' depends on axioms: [propext]\n'Hadamard.x' depends on axioms: [sorryAx]",['Hadamard.x'])
except RuntimeError: pass
else: raise AssertionError('conflicting forbidden axiom accepted')
# Regression for R02's invalid import path, using a synthetic shared checkout.
from tempfile import TemporaryDirectory
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    src = root / 'Example.lean'
    lib = root / 'mathlib'
    good = lib / 'Mathlib/LinearAlgebra/Matrix/Notation.lean'
    good.parent.mkdir(parents=True)
    good.write_text('', encoding='utf-8')
    with patch.object(v, 'ROOT', root), patch.object(v, 'emit'):
        src.write_text('module\npublic import Mathlib.LinearAlgebra.Matrix.Notation\n', encoding='utf-8')
        v.check_mathlib_imports({'files': {'Example.lean': ''}}, lib)
        src.write_text('module\npublic import Mathlib.Data.Matrix.Notation\n', encoding='utf-8')
        try:
            v.check_mathlib_imports({'files': {'Example.lean': ''}}, lib)
        except RuntimeError as exc:
            assert 'Mathlib.Data.Matrix.Notation' in str(exc) and 'Example.lean' in str(exc)
        else:
            raise AssertionError('missing direct import accepted')
print('PASS: 15 simulated build-flow, import-path and audit checks (not a real Lake build)')

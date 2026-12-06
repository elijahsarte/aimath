"""Exact arithmetic and source checks only; no Lean or formal promotion."""
import json
import sys
from verify_build import validate_inputs, verify_numerical_inputs


def main():
    if not __debug__:
        print('PYTHON GATE: FAIL; assertions disabled', file=sys.stderr)
        return 1
    try:
        inputs = validate_inputs()
        if inputs == 1:
            return 1
        _, _, registry, _ = inputs
        result = verify_numerical_inputs(registry)
        if result == 1:
            return 1
        verified, targets = result
        print('Exact target calculation:', json.dumps(targets, sort_keys=True))
        print('PYTHON GATE: PASS; exact numerical checks and source integrity only.')
        print('Registered checker count:', len(verified))
        print('No Lean invocation or formal certification; analytic premises remain external.')
        return 0
    except Exception as exc:
        print('PYTHON GATE: FAIL;', repr(exc), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Read-only exact candidate verification; never invokes Lean."""
import os
import sys

# Set before importing local modules; inherited by subprocesses as well.
sys.dont_write_bytecode = True
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
from verify_build import main

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:], python_only=True))

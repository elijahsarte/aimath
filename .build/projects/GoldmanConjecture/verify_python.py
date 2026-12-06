#!/usr/bin/env python3
"""Genuine source integrity and exact arithmetic gate; never invokes Lean."""
import sys
from verify_build import main

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:], python_only=True))

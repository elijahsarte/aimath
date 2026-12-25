"""Reuse the exact distinguished-root solver for the four-edge matching."""
from cross_bounds import test
for goal in (1,2):
    test((1,2,4,8),goal)

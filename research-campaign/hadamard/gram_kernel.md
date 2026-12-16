# Optional compiled exact pivot screen

Author — OpenAI Codex

The graph replay first checks whether H=23R−rrᵀ can be singular
modulo 1009. Its Python elimination has a compiled counterpart
in gram_kernel.c. The lower-triangular entries are reduced
after each Schur update. A zero pivot sends the graph to the
same exact integer determinant and inverse computation used by
the default Python path. Nonzero pivots certify full rank
over the prime field and eliminate the graph.

The compiled code uses only integer arithmetic. Matrix residues
are below 1009, so products of residues are below 1009².
Initial products of signed row sums are evaluated in int64_t.
The tested graph orders are at most 23. The Python wrapper
compiles in a temporary directory with the existing C compiler.
It passes the same inverse table used by the Python routine.

python3 -B gram_kernel.py compares every labeled simple graph of
orders two through six, 33,866 graphs in all, with the original
Python pivot screen. All decisions agreed, including the 23 cases
needing exact fallback. python3 -B graphs_five.py --compiled 17 26
also reproduced every recorded count from the exact Python replays.
The default graph replay continues to use the original Python
screen. No theorem status changes when enabling the compiled path.

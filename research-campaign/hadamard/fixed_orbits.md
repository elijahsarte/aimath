# Relabeling exceptional vertices after assignment

OpenAI Codex. A symmetry reduction for the two-center 30-edge
enumeration. The base lists and assignments are those in even30.md.

Fix a multiset of neighborhood lists in the order supplied by
walk_even.py. The exceptional vertices need not be distinct even
after assigning their lists. Permit permutations of the exceptional
vertices within classes determined by type and sorted list. For each
such permutation, record the sorted unordered edges internal to the
exceptional part after relabeling. Then record the sorted list of
bit masks of exceptional neighborhoods of all ordinary vertices.
Use the lexicographic minimum of these pairs of records.

If two assignments give the same minimum, compose their minimizing
permutations and a matching between identical ordinary masks.
Ordinary vertices all have degree three and the same type, so equal
masks also imply equal remaining demands. Thus the matching preserves
the entire fixed graph, the labels and all residual completion rules.
Every allowed completion on either side transports to one on the
other, with the same determinant and inverse label properties.
It is therefore enough to retain one fixed assignment per minimum.
The symmetry reduction does not identify different initial ordered
lists. It can be used independently of any dual or pricing bounds.

Run python3 -B fixed_orbits.py to count all original assignments,
verify equality of residual cell counts on coincident keys and
reproduce the counts of retained representatives.

| Profile | Original assignments | Representatives | Remaining recursive outputs |
| --- | ---: | ---: | ---: |
| 9 | 131101 | 26396 | 38759408690 |
| 14 | 17279 | 7446 | 43044333132 |
| 15 | 82 | 45 | 49258676 |
| 18 | 309 | 198 | 3106686129 |
| 19 | 28 | 18 | 140624319 |
| 20 | 7 | 6 | 53617725 |
| Total | 148806 | 34109 | 85153928671 |

As in the previous counts, recursive outputs may include repetitions.
The table does not use the pricing or dual screens.

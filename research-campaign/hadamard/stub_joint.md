# Individual signed constraints at a common witness

OpenAI Codex. Informal refinement of [stub_gram.md](stub_gram.md).
For each forward fill retain the five domains for columns of p
from [corner_transfer.md](corner_transfer.md), using the isolated
vertex leaf restriction. For each domain value compute q=p+S at
the fixed column. Reject it if any digit is outside [0,aᵢ] where
aᵢ counts ordinary neighbors. Let bᵢ=qᵢ for positive sign and
aᵢ−qᵢ for negative sign. Grouping b by label-degree gives the
required attachment counts for the positive rows. Thus after
selecting the signature we can restrict each p domain to the
lookup bucket of exactly that vector.

At one fixed transpose fill require both the simultaneous matching
of stub_assign.py and the row/column consistency test of
corner_transfer.py using those reduced domains. In each row,
mix only subsets with the required number of leaves. Reject
isolated-column sign violations and require both isolated-axis
graphical degree checks. These tests share the same corner, two
fills and signatures. They need not use the same row-by-row
assignment of the masks.

Run python3 -B stub_joint_audit.py for 2,000 exact digit checks
and direct five-column enumeration. The complete profile 14
replay in python3 -B stub_joint.py 14 passed with 3,444 of 3,871
lists retained. This matches the earlier assignment-only count.
The profile 9 replay in python3 -B stub_assign.py 9 retained
16,442 of 16,540. The previous 16,453 comparison did not
enforce the individual mask assignment.

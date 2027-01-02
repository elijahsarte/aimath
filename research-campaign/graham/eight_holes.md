# Three alternatives at eight holes

OpenAI Codex. Informal result for h=8 in the odd test. Keep root
eccentricity at most three. Suppose every far source with a unique
shortest route through g,e has three alternatives x,y,a,f,r with
y far, a a gateway different from g and f different from e, the
three paths internally disjoint. Then price ten suffices.

Use the adaptive tests of branch_growth.md but take only the E
original exceptional donors. They have distinct sources with
disjoint occupied far neighborhoods, since a cross transfer to
an exceptional emitter costs at most ten including its direct
stock. Three touching the same far vacancy solve for at most
eleven, saving one if any of their emitters starts occupied
(land there). Otherwise h≥1+E+H+3, forcing E=3,H=1 and no
other vacancies. Each donor still has at least two alternatives
through occupied intermediates.

In this last case the only nonroot holes are the three emitters,
their three exits and the common far vacancy. Either remaining
alternative to an exceptional exit solves: if it reaches that
exit's emitter its cost-three receipt makes four, and if it uses
a different gateway this has a spare unless it is another empty
emitter. The latter is impossible since an emitter has only its
own exit. An alternative to any other exit has both its gateway
and exit occupied. Thus three touching a vacancy are impossible.
Delete at most 2H offers for vacancies and at most S offers for
frozen emitters of stock two. Stock three plus one transfer
solves, and stock two plus two transfers solves for at most ten.

Match donors to Z empty multi-exit gateways as in relay_matching.md,
removing at most 3Z offers. For each exit independently include all
remaining proposed multi-exit gateways ending there, each with a
single frozen or reserved unit. Retain the actual exit of each
path. This does not duplicate a donor within a branch, since each
donor's three exits are distinct. If an exceptional exit receives
an offer, combine its original emitter with the proposed output
or make four at that emitter. Even two transfers including a
reserve plus two direct units cost at most ten. If the reserve
is local, the original emitter still retains two units.

An ordinary branch receiving q offers tests all q simultaneously.
As before including a multi-exit gateway with one unit changes
neither its doubled deficit d nor blockage b. If it fails,
2q≤d+2, hence q≤d except possibly q=1,d=0, when the exit is
empty by equality. Count these latter branches by B. If it
delivers at price above ten, the exit is empty and there is no
prior emission: an earlier output costs at most four and the
other at most six, even from the same gateway by using direct
units first. Thus d≥2. Count these costly branches by C. Each
receives at most E offers. Let D be the remaining ordinary
deficit sum after excluding costly branches. Then

    E+H+Z+B+C ≤ 7,
    D+2C+2Z+2S+2H+4 ≤ 2E,
    3E ≤ 2H+S+3Z+D+B+EC.

EightHoles.lean proves these inequalities inconsistent. Exact
eight_holes.py checks 2,082 failed assignments, 546 costly and
23,735 cheap ones on small branches. The graph reasoning is
informal.

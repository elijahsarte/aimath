# Three majority exits

OpenAI Codex. Informal strengthening of majority_offers.md. Under
the same root, packing and n sufficiency hypotheses it suffices
that each admissible multiset have **three** majority exits.
Consequently 2k>N+2 suffices for the fixed set criterion there.
For example, six votes per source among nine exits suffice.

Keep the proof through the simultaneous deficit argument. All
three majority exits are nonexceptional, empty and receive at
least two transfers in their separate tests. At least two pass
the doubled deficit threshold. If E=H+2 all three pass, since
W≤2E forces zero total deficit. Write a≤b≤c for the counts of
empty gateways having only the respective majority exit.

## Early termination at a second exceptional exit

Choose a local token at exceptional source x and its packing
of five short paths. In counting their obstructions ignore r,
all E−1 exceptional exits other than the one belonging to x,
and the a+b+c gateways just counted. Each ignored gateway
on one of these paths forces its majority exit on the path:
x is not adjacent to the gateway by uniqueness, so the remaining
two steps have to be a shortest suffix. That exit is not ignored.

If a path avoids all remaining holes, its only possible internal
holes are other exceptional exits. With none, relay as usual.
Otherwise stop at the first such exit f. The prefix has length
at most three and costs at most four. The exceptional emitter
at f receives at least two direct tokens in its test. Neither
is the token at x by locality. Send those pairs to the emitter
and combine their arrivals there without using its initial spare.
This costs four and provides the second arrival at f. The prefix
used only spares besides its own pair, so both operations coexist,
even if the emitter was on the prefix. Thus failure requires five
distinct remaining holes, yielding

    h ≥ 5 + E + a + b + c.

## Price comparison

Put s=1 if H=0 and s=0 otherwise. Whenever a traced packet uses
a transfer and H=0, prioritize the first transfer at its far
intermediate, using that site's spare. This saves one relative
to pricing all transfers at four. Transfers there can be assigned
to either of its two destinations. If none is used, only ordinary
units costing at most two are needed.

With a=0 the two distinct occupied gateway choices give price
at most 10−s. At a forced branch with one vacant gateway the
price is at most 13−s. Indeed for two transfers the trace costs
at most twelve, and for three or more one can use either two
distinct occupied destinations or three transfers at the same
occupied destination. In the latter case all available occupied
choices coincide, so a first transfer can be used. Any forced
branch gives price at most 16−s.

If a=0 then h≥7, and h≥8 unless H=0. If a=b=1 one is forced,
and h≥10 with H=0 at equality. If a=1<b and E=H+2 the first
is forced with the same budget. In all other cases with a>0,
either a≥2 or E≥H+3 and b≥2. Hence h≥13 with H=0 at equality.
All prices fit h+2.

ThreeMajorities.lean verifies the budget cases, tight deficit and
counting implication. three_majorities.py checks 156,232 finite
profiles. The path and prism arguments are informal.

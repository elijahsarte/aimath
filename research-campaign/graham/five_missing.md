# The fourth exit has no direct donor

OpenAI Codex. Informal extension of five_network.md. Keep the
five-hole configuration with all four nonroot holes exits.
Suppose all gateways have just one exit. All six tokens are far.
Assume any single-gateway donor has three internally disjoint short
paths including its direct path. Suppose exactly three exits are
directly accessible to donors. Then there is a delivery for seven
or two deliveries.

Indeed no direct column has more than two donors, and a doubled
column must have one common direct gateway, by four_packing.md.
All donors therefore have a unique gateway, two in each group.
Each offers two other columns through distinct far intermediates.
For an active column it must hit its designated gateway, since
otherwise a direct offer and this new path combine for seven.
The fourth column may have several new gateways.

## Two kinds of identification

five_missing.py adapts the quotient search of five_network.py
to far labels and new gateway labels. Start with one distinct
new gateway per offer to the fourth exit. Allow a transit arc
of capacity one at any nontarget gateway, returning to any of
its indicated far neighbors. Test the following packets.

* Three arrivals each at gateways of two distinct exits.
* Three arrivals at one active gateway and one arrival at each
  of two different new gateways. Each new gateway then uses its
  spare to put one pebble at the fourth exit.

The second packet uses only five tokens. Each search is an
integral flow with total sink capacity equal to demand. Drop
cycles before projecting to physical walks. An identification
preserves this packet unless it merges two spent far spares
or two touched new gateways (transit or target). Thus branch
on those pairs only. Source classes never include a label
indicating another gateway. Each branch decreases the total
number of classes. The proof allows merging arbitrary unused
gateways, even with used ones. The edge images still exist
and do not need an extra spare.

Exact Python checked 216 patterns and 1,275 quotient states with
zero failures. The graph lifting and coverage proof are informal.
The next obstruction is a fourth column isolated by a near token
or a token with two direct gateways to that column. In that
case five remaining donors cannot in general spend three tokens
at each of two common gateways.

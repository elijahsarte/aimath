# Small separators in the two-route problem

The base root r has ordinary bound p and satisfies TwoLong. A deep
vertex is outside distance two. DeepConnected at k means that no
set of fewer than k vertices separates any deep vertex from r, with
both endpoints retained.

* FullRelay works without TwoLong. At an order-sufficient root,
  two pairs plus a singleton on every non-root vertex suffice for
  two deliveries. A thin flow cut would give a one-vertex separator.
  RootCut rules it out by putting a pair behind the separator and
  placing singletons everywhere except the separator and root.
* RelayBoundary uses the parity remainder for the relay stock. An
  unsolved two-unit demand with ceiling mass above the order and
  empty root has a cut with fewer vertices than pairs, enclosing all
  but at most one pair. The cut consists of even sites other than
  the root and at most one extra vertex, after deleting overlap.
* DeepBoundary uses reachable normalization. A two-route failure
  requires p equal to the order, and four or five pairs after
  normalization. RootCut excludes a boundary of size one. Two
  distinct final holes then force four pairs by the mass count.
* For five pairs, FourGather counts at least ten incidences with at
  most three empty final neighbors. Four units see a common final.
  Different intermediates from distinct sources would pay for one
  delivery using six pebbles, leaving p for another. Hence the four
  units can use one common intermediate and deliver without touching
  singleton stock. A remaining pair could relay through every occupied
  site. If it fails, at most three missing singletons separate its
  source from r. This is LongFailure.five_boundary.
* FourConnected therefore proves odd sufficiency at DeepConnected 4
  and the product bound p times the partner order for exterior chains
  at every partner target. This is conditional on the graph hypotheses.

The exact Python check deep_cuts.py found four failed profiles at order
eight and 1,108 at order nine in the stored catalogue. Each had four
pairs and a source with minimum cut two. Exactly 54 order-nine failures
allowed three distinct final neighbors, the rest allowed two. All eight
order-nine test profiles at roots with minimum deep cut three passed.
This finite observation does not prove the threshold three in general.

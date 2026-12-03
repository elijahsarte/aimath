# Revision 49b — explicit polar positivity

Host revision 49 compiled the lower theorem but failed at GreenPolar49 lines 39 and 46. The tactic `positivity` did not extract the positive radius from the conjunction `hp'.1`. Use the already established positive radius and positive cutoff explicitly via `add_nonneg` and `add_pos`. The existing `nlinarith` square comparison arguments are unchanged. No theorem statement, external axiom, numeric record, or gate is changed. Host compilation and replay still required.

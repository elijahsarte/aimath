# Mandatory global bounds reporting

Revision 06c retains the exact 21 Lean source files that passed the supplied 06b build log. Only the verifier, revision manifest, documentation and Python regression tests change. The incremental installer and Lake invocation are unchanged.

The verifier now prints a global interval following every clean build, including a fully cached build. It does not report a successful interval after a failed build. The printed bounds are the established literature interval, not independent Lean proofs of the literature premises. The lower endpoint is checked for outward rounding with rational arithmetic. Conditional scalar gains are not reported as global improvements.

The metadata deliberately rejects any unreviewed new global improvement; when a new unconditional proof is actually established, the report integration and its tests must be updated in that revision. No new mathematics is attempted in this maintenance revision.

Run `python -B test_bounds_report.py` for the five Python regression tests (simulated Lake output). Run `python verify_build.py` for incremental project verification and the mandatory bounds report.

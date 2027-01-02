# Revision 22b: redundant Beltrami hypothesis

Revision 22 compiled all 53 Lean files (18,397 jobs), but the strict gate rejected the unused `hb : 0 ≤ b` binding in `beltrami_bound22`. Remove that binding: under the contradiction `t < b` and `0 ≤ t`, the existing proof derives `0 < b+t` without it. No downstream Lean caller uses the theorem. No tactic or conclusion changes; no linter suppression, added axiom, or mathematical research advance. Existing external certificates are unchanged. A fresh warning-free Lean build and certificate replay remain necessary.

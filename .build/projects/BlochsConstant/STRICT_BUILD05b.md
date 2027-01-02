# Revision 05b: final audit correction

The user-provided revision 05 build log showed zero warnings, 17 of 19 sources individually successful, and one independent error in ResearchAudit04.lean. The root module was blocked by it.

Only that Lean file changes. The quadratic barrier regression now changes the derivative goal to the exact pointwise function notation produced by hasDerivAt_id, substitutes the known root, and normalizes the result. The regression proposition, all mathematical assumptions, the other 18 Lean sources, the toolchain and Lake configuration are unchanged. The manifest and verifier revision are updated. No linters are disabled.

Lean is not installed in the authoring environment; this patch is source-reviewed, not kernel-verified. Run python -X utf8 verify_build.py --fresh before continuing research.

# Structural implementation 03

Overlay for Documents/BlochResearch, requiring the first project ZIP. It also includes the second patch's files. No update to lakefile or toolchain is needed. The Core noncomputability correction is included.

- ContourInverse: counted multiplicity one implies a unique simple root; constructs the global holomorphic inverse via choice and Mathlib's strict local inverse theorem; shrinks inverse disks.
- ContourCover: precise boundary stability and root-count interface; proves robust polynomial contour certificate for every target point; finite cover implies Guaranteed; abstract compact finite subcover extraction. The actual argument principle on polygonal domains and compactness of the normalized family are not yet formalized; the interface requires proofs, not axioms. The Python checker is not a Lean proof of its outputs.
- VariationalEnergy: positivity of a bilinear form gives trial energy inequality; weak residual, finite Galerkin certificate, matrix solve, and upper-witness conversion retaining 2π. Actual Green weak equation and certified stiffness/residual integrals are not yet supplied.
- AffineGeometry: two independent affine maps agree on slit; injectivity, conductivity quadratic positivity, actual circumcenter radius formula and global witness promotion from a certified cap. Gluing the compact Riemann surface and obtaining normalized uniformization and global radius cap remain open.
- StructuralAudit: four Lean regression examples and axiom prints. Root module now imports these modules. No sorry, admit or new axiom declarations.

No Lean executable or network access in the generation container: source written but not compiled here. Python contour tests rerun; those are separate from Lean. No new global bounds. Zhang upstream (https://github.com/zhangteng2000/Bloch-constant) is not merged or recompiled. It uses its own project and formal definition of Bloch constant; do not silently identify with the present Core.B definition without a bridge. Literature endpoints retained independently of local build success.

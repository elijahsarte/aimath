# Mathematics

Formal mathematical research in Lean. The repository contains independent research projects:

- `BlochsConstant/`, `GoldmanConjecture/`, `HadamardMaximalDeterminant/`, `GrahamsPebblingConjecture/`: Lean source files.
- `.build/projects/`: project-specific Lake configuration, verifiers and auxiliary research files.
- `.build/config/`: pinned project build and report commands.
- `.build/requests/`: temporary compilation inputs, including executable ZIPs where applicable.
- `build_research.py` and `.github/workflows/verification.yml`: reproducible verification and parallel CI.

Pushes to `main` do not trigger compilation. Explicit workflow dispatch selects a project and exact published revision, or builds all configured projects when no project is specified. Each job reconstructs its Lake workspace, resolves its pinned dependencies, executes the project verifier and uploads the complete UTF-8 output and verified result artifact, including nonzero exit codes.

Local workspaces, credentials, build caches and compiled artifacts are excluded from Git. GitHub Actions usage is subject to the repository's billing and storage limits.

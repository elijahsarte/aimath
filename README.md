# AIMath

Private research monorepository managed by Lean Proof Dashboard v16.

- `BlochsConstant/`, `GoldmanConjecture/`, `HadamardMaximalDeterminant/`: Lean research source files only, preserving their module paths.
- `.build/projects/<project>/`: separate toolchain, Lake configuration, verification scripts and supported input files for each project.
- `.build/config/`: independent runner/build/report configuration.
- `.build/requests/`: short-lived dashboard build requests, including executable patch ZIPs when applicable; completed requests are retired from the current tree (Git history retains them).
- `build_research.py` and `.github/workflows/aimath.yml`: shared CI entry point and changed-project matrix.

Pushing to `main` triggers the planner; affected projects compile independently in standard hosted runners. A manual workflow run builds all configured projects. Each job reconstructs a separate Lake workspace and uploads its log and result artifact, including nonzero Lean exit codes. The dashboard downloads the exact matching artifact and uses its existing serialized Desktop Input Broker to submit results to the configured Chrome tab. The dashboard's optional source watcher commits and pushes clean, unstaged `.lean` edits in the three research folders. Other edits require a deliberate Git commit and push.

Cloud runner caches and local build workspaces are not part of this repository. Do not commit credentials, machine-specific cache directories, or compiled artifacts. Private Actions compute, artifact and cache usage are subject to your GitHub plan and spending limits.

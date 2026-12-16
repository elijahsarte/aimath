# Staged mathematical research

Use exact Python computations for exploratory revisions, with separate read-only `verify_python.py` entry points where supported. Every mathematical candidate must retain complete exact input and coverage checks. Periodically consolidate advances into Lean statements and proofs, then run the ordinary full `verify_build.py` (or configured full verifier). Python-only candidates are not formally certified. Preserve source-integrity, warning, axiom, and named theorem-promotion audits and distinguish conditional/external assumptions. Failed candidates do not invalidate earlier verified checkpoints. Eight distinct exactly checked candidates is a recommended automatic target, not a required research loop; zero, one, fewer, or more exploratory steps are acceptable. Request formal verification whenever mathematically appropriate, and never postpone a mandatory gate. Publishing source alone does not certify a result. Explicit CI dispatch always performs full verification.

## Five-project research campaign

Continue Graham without dropping unpublished work. Maintain independent lanes for
GrahamsPebblingConjecture, BlochsConstant, GoldmanConjecture,
HadamardMaximalDeterminant and OverfullConjecture. Read each actual source
statement and its latest local and upstream history. Inspect the sibling
aimath-four-projects checkout read-only. Preserve existing instructions and
verification gates. Check shell, Git, Python and utility access before assigning
exclusive project ownership to independent agents. Interleave remaining lanes
fairly and continue unaffected work through local failures.

Prioritize new proofs, structural reductions, exact Python certificates and
counterexample searches. Label numerical evidence, exact finite checks,
conjectures, informal arguments and Lean results separately. Serialize heavy
builds, reuse the installed pinned toolchain and compiled packages. Aim for
targeted Lean checks hourly or at milestones in the four additional lanes and
the established Graham cadence. Never weaken audits or claims to pass a check.

Maintain per-project progress.md files in research-campaign with the strongest
results, evidence, failed approaches, obstacles, next directions and remote
status. Inspect branch, remote, upstream and changes before publishing. Commit
only intended source and records. Push every 15–30 minutes with changes and
at major results, using dedicated research branches if necessary. Verify remote
reachability independently. Preserve unpublished checkpoints on access failure.
Never force push, discard concurrent changes, expose secrets or stage caches.
Continue autonomously until solved, interrupted or genuinely resource limited.

Keep the five lanes recoverable across interruptions. Recheck remote heads
and unpublished local work before restarting a computation. Use python3,
existing compatible Lean packages and bounded CPU workloads. When direct
Git writes fail, a GitHub connector checkpoint must match the intended Git
tree and be independently confirmed with a remote ref lookup. Keep local
commit history intact even if the connector checkpoints several commits
together. Record both the publication status and verification scope.

### Publication gate and recovery across checkouts

The five ongoing lanes are GrahamsPebblingConjecture, BlochsConstant,
GoldmanConjecture (the Goodman question in its Lean sources),
HadamardMaximalDeterminant and OverfullConjecture. Use independent
owners after testing shell, Python, source and toolchain access. When
slots are limited, interleave the remaining lanes in the parent session.
Compare local branches, other checkouts and dashboard snapshots read-only.
Never overwrite another session's working files. Preserve the Graham
research branch separately from the five-project campaign.

The latest publication instruction supersedes offline continuation.
If a checkpoint cannot be committed and published, pause all mathematical
work until publication succeeds. Resume only after independently verifying
the remote refs. A local commit or bundle alone is insufficient. Use only
authorized GitHub credentials and never put their values in files or logs.

### Research attribution

Credit new research produced by OpenAI Codex to OpenAI Codex in the
research notes and Git author field. Preserve existing contributors'
attribution and commit history. Use command-scoped Git identity settings
so the shared checkout retains its configuration.

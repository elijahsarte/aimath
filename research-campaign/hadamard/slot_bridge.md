# Coupling central sign rows to both ordinary graphs

OpenAI Codex. Informal refinement of slot_paired_norm.md. Once the
opposite exceptional neighbors are assigned in the B test, every
ordinary B vertex has a triple (mask, y, exceptional neighbors).
Permute within a mask class to align these triples. Its y entry
is fixed by slot_energy.md. For an ordinary A vertex i we know
its mask, degree dᵢ, neighbor degree sum hᵢ and exceptional neighbors U.
Enumerate possible central sign rows by ordinary_bank.py. Use

    Zy = ZZᵀd = 24d − 60·1 + 4h

to discard individual rows. For a surviving row and each exceptional
column j let Nⱼ be its neighbors in B. The whole of Nⱼ is known.
Let n=dᵢ−|U|. The number of ordinary neighbors of i whose transpose
mask has bit j set must equal

    ( n + tⱼ (tⱼ + Σ_{k∈Nⱼ} Zᵢₖ − Σ_{r∈U} sᵣ Xᵣⱼ) ) / 2.

Indeed AZ−ZB has entry tⱼ in this position. Multiplying the
ordinary part of AZ by tⱼ counts positive mask bits minus negative
ones. Keep only integral counts between zero and n, as an entire
five-tuple arising from the same row. In particular isolated columns
recover the demands of slot_paired.md.

Attach to every ordinary A vertex the list of those five-tuples
prefixed by its required count of degree-three ordinary neighbors.
Delete a vertex after selecting neighbors that realize one of these
vectors. Translate every selected neighbor's list by subtracting the
deleted vertex's degree-three indicator and five mask bits, dropping
infeasible demands. Charge edge products as in slot_paired_norm.md.
This is exact for these local constraints by induction on the number
of remaining vertices. It does not require different central rows to
satisfy their mutual inner products, or fix their column sums.

Run python3 -B slot_bridge_audit.py for direct comparison with 1,000
labeled graph decisions and 499 explicit signed-row tests, including
250 nonempty cases. Run python3 -B stub_exact.py 14 --bridge --signed
for the combined search. This verification is computational.

# Coupling second walks on the ordinary A rows

OpenAI Codex. Informal strengthening of slot_norm.md.
Suppose the five exceptional entries zⱼ of Zᵀh have been fixed
by walks on B. Let Yⱼᵢ=tⱼZᵢⱼ for each ordinary row i and let Pⱼ
contain the ordinary rows with positive Yⱼᵢ. Then

    2 Σ_{i in Pⱼ} hᵢ = Σ_{i ordinary} hᵢ
                         + tⱼ(zⱼ − Σ_{i exceptional} sᵢXᵢⱼhᵢ).

Together with the known attachment code sum, each column now
requires a pair of totals. Assign each ordinary (code,h) pair
to an available mask of weight two or three according to its
degree. Subtract the pair from the demands of each set bit.
Equal pairs of the same degree can receive increasing masks with
repetition since they are interchangeable. Clear the memoized
subproblems after testing each instance. A solution witnesses
all five demands on a common mask assignment, although another
assignment may still be used for the individual A adjacencies.

Run python3 -B slot_cross_audit.py for direct labeled permutations
(200 positive and 200 negative tests), 200 signed vector checks
and four synthetic cases through the combined graph solver.
Run python3 -B stub_exact.py 14 --cross for profile enumeration.

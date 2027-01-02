# Sharing price between reciprocal incidences

OpenAI Codex. Informal exact exclusion argument under price_diagonal.md.
Each local option at i is a neighbor mask N and a price cᵢ(N).
For each pair i,j transfer an integer Δ by adding Δ at every option
of i containing j and subtracting Δ at every option of j containing
i. In a graph the two indicators agree, so every completion keeps
its total price. Negative individual prices after transfers are safe.
The deletion rule comparing an option with the sum of the minimum
prices at all other vertices remains valid.

To choose Δ, let A₀,A₁ be the minimum costs at i without and with
j. Define B₀,B₁ at j in reverse. Skip if any class is empty. The
pair contribution to the independent minimum sum becomes

    min(A₀,A₁+Δ) + min(B₀,B₁−Δ).

Its maximum is min(A₀+B₀,A₁+B₁), attained between A₀−A₁ and B₁−B₀.
Take the integer midpoint rounded toward zero and clip to ±2⁹⁶.
Clipping can reduce the improvement but always preserves the
completion price. In one sweep visit each pair in decreasing-endpoint
representation i>j, with i and then j increasing. Repeat reciprocal
incidence propagation and the global budget test after each sweep.
Use at most four sweeps, skipping diffusion entirely if the initial
budget exceeds four times the independent minimum sum. No optimality
or convergence claim is needed.

The unshifted local prices are below 2¹⁰⁰ by price_lower.md. Each
option is touched at most 4·22 times. Prices therefore have magnitude
below 2¹⁰³ and all differences, sums over at most 23 vertices and
budget comparisons fit signed 128 bits. The missing-class sentinel
2¹¹⁸ never enters a sum or difference.

Run python3 -B price_diffuse_audit.py for independent random integer
local prices checked against exhaustive exact minima. Then run
python3 -B price_diffuse.py to record all profile 14 outcomes after
the diagonal and transfer steps. No Lean claim.

The independent audit retained all 2,038 nonzero realizable degree
vectors through order six at exact minimum price. At one below the
minimum, ordinary propagation excluded 940 cases and price transfers
excluded 900 more. On profile 14 the transfers eliminate 152 further
representatives across 88 entire lists. The 4,122 surviving representatives
span 2,335 lists and 31,035,574,897 recursive outputs. The assignments
are still necessary-test survivors only. The diagonal and transfer
overlap with energy can be checked by python3 -B price_diffuse_cross.py.

The energy replay retained six of the nine new diagonal exclusions
and 77 of the 88 transfer exclusions, reducing the joint upper
bound from 2,183 to 2,177 and finally 2,100.

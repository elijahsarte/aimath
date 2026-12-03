module

public import Hadamard.Bounds.BlockModel
@[expose] public section

namespace Hadamard

-- A finite arithmetic certificate: below record, between consecutive lattice
-- squares, or explicitly belonging to the sixteen excluded partitions.
def excludedSizes23 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 2, 2, 2, 4, 9], [1, 1, 1, 1, 4, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 6], [1, 1, 1, 2, 2, 2, 2, 2, 5, 5], [1, 1, 1, 2, 2, 2, 2, 3, 9], [1, 1, 1, 2, 2, 2, 5, 9], [1, 1, 1, 2, 3, 5, 5, 5], [1, 1, 1, 2, 6, 6, 6], [1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 4, 4, 4, 8], [1, 1, 1, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 5], [2, 2, 2, 8, 9], [2, 2, 5, 5, 9], [5, 5, 5, 8]]

def scalarSieveOK23 (p : List ℕ) (r : ℕ) : Prop :=
  blockModel 23 p ≤ (2779447296000000 : ℚ)^2 ∨
  ((2^22*(r : ℚ))^2 < blockModel 23 p ∧
    blockModel 23 p < (2^22*((r : ℚ)+1))^2) ∨ p ∈ excludedSizes23

instance (p : List ℕ) (r : ℕ) : Decidable (scalarSieveOK23 p r) := by
  unfold scalarSieveOK23
  infer_instance

theorem scalarSieveOK23_sound {p : List ℕ} {r d : ℕ}
    (h : scalarSieveOK23 p r) (hd : blockModel 23 p = (2^22*(d : ℚ))^2)
    (hlarge : 662671875 < d) : p ∈ excludedSizes23 := by
  unfold scalarSieveOK23 at h
  rcases h with h | h | h
  · exfalso
    have hh : (662671875 : ℚ) + 1 ≤ (d : ℚ) := by
      exact_mod_cast (show 662671875 + 1 ≤ d by omega)
    have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℚ) ≤ 2^22 by norm_num)
    have hsq := pow_le_pow_left₀ (show (0 : ℚ) ≤ 2^22*((662671875 : ℚ)+1) by norm_num) hp 2
    rw [hd] at h
    have hbad : (2779447296000000 : ℚ)^2 < (2^22*((662671875 : ℚ)+1))^2 := by norm_num
    exact (not_lt_of_ge (le_trans hsq h)) hbad
  · exfalso
    rcases h with ⟨hl, hu⟩
    rw [hd] at hl hu
    by_cases hr : d ≤ r
    · have hq : (d : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      have hm := mul_le_mul_of_nonneg_left hq (show (0 : ℚ) ≤ 2^22 by norm_num)
      have hs := pow_le_pow_left₀ (show (0 : ℚ) ≤ 2^22*(d : ℚ) by positivity) hm 2
      exact (not_lt_of_ge hs) hl
    · have hq : (r : ℚ)+1 ≤ (d : ℚ) := by exact_mod_cast (show r+1 ≤ d by omega)
      have hm := mul_le_mul_of_nonneg_left hq (show (0 : ℚ) ≤ 2^22 by norm_num)
      have hs := pow_le_pow_left₀ (show (0 : ℚ) ≤ 2^22*((r : ℚ)+1) by positivity) hm 2
      exact (not_lt_of_ge hs) hu
  · exact h

-- Enumerate nondecreasing positive partitions with at most fuel entries.
def sortedParts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel+1, n, lo => if n = 0 then [[]] else
      ((List.range (n+1)).filter (fun k => decide (lo ≤ k))).flatMap
        (fun k => (sortedParts fuel (n-k) k).map (List.cons k))

def OrderedParts : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, k::ks => lo ≤ k ∧ OrderedParts k ks

theorem sortedParts_complete (fuel n lo : ℕ) (p : List ℕ)
    (hlo : 0 < lo) (hord : OrderedParts lo p) (hsum : p.sum = n)
    (hlen : p.length ≤ fuel) : p ∈ sortedParts fuel n lo := by
  induction fuel generalizing n lo p with
  | zero =>
      cases p with
      | nil =>
          simp only [List.sum_nil] at hsum
          subst n
          simp [sortedParts]
      | cons k ks => simp at hlen
  | succ fuel ih =>
      cases p with
      | nil =>
          simp only [List.sum_nil] at hsum
          subst n
          simp [sortedParts]
      | cons k ks =>
          change lo ≤ k ∧ OrderedParts k ks at hord
          have hk : 0 < k := lt_of_lt_of_le hlo hord.1
          have hsum' : k + ks.sum = n := by simpa only [List.sum_cons] using hsum
          have hn : n ≠ 0 := by omega
          have hlen' : ks.length ≤ fuel := by simpa using hlen
          have hs : ks.sum = n-k := by omega
          have ht := ih (n-k) k ks hk hord.2 hs hlen'
          simp only [sortedParts, hn, ite_false, List.mem_flatMap]
          refine ⟨k, ?_, ?_⟩
          · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨by omega, hord.1⟩
          · exact List.mem_map.mpr ⟨ks, ht, rfl⟩

theorem orderedParts_length_le_sum (lo : ℕ) (p : List ℕ)
    (hlo : 0 < lo) (hord : OrderedParts lo p) : p.length ≤ p.sum := by
  induction p generalizing lo with
  | nil => simp
  | cons k ks ih =>
      change lo ≤ k ∧ OrderedParts k ks at hord
      have hk : 0 < k := lt_of_lt_of_le hlo hord.1
      have ht := ih k hk hord.2
      simp only [List.length_cons, List.sum_cons]
      omega

end Hadamard

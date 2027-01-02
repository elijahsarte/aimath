module

public import Hadamard.Core
@[expose] public section

namespace Hadamard

def encode {n : ℕ} (B : Fin n → Fin n → Bool) : ZMatrix n :=
  fun i j => if B i j then -1 else 1

theorem encode_sign {n : ℕ} (B : Fin n → Fin n → Bool) : IsSign (encode B) := by
  intro i j
  cases h : B i j <;> simp [encode, h]

theorem encode_surjective {n : ℕ} {A : ZMatrix n} (h : IsSign A) :
    ∃ B : Fin n → Fin n → Bool, encode B = A := by
  refine ⟨fun i j => decide (A i j = -1), ?_⟩
  ext i j
  rcases h i j with h' | h' <;> simp [encode, h']

theorem maximum_exists (n : ℕ) : ∃ d, MaximumValue n d := by
  classical
  obtain ⟨B, _, hB⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n → Fin n → Bool)) (fun B => score (encode B))
    ⟨fun _ _ => false, Finset.mem_univ _⟩
  refine ⟨score (encode B), ⟨encode B, encode_sign B, rfl⟩, ?_⟩
  intro A hA
  obtain ⟨C, hC⟩ := encode_surjective hA
  rw [← hC]
  exact hB C (Finset.mem_univ _)

theorem maximum_unique {n d e : ℕ} (hd : MaximumValue n d) (he : MaximumValue n e) : d = e := by
  obtain ⟨A, hA, hAd⟩ := hd.1
  obtain ⟨B, hB, hBe⟩ := he.1
  have h1 := he.2 A hA
  have h2 := hd.2 B hB
  omega

-- This is existence of a maximum function, not an explicit solution of it.
theorem maximum_function_exists : MaximumFunctionExists := by
  classical
  exact ⟨fun n => Classical.choose (maximum_exists n),
    fun n => Classical.choose_spec (maximum_exists n)⟩

end Hadamard

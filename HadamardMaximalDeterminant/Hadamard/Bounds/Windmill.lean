import Init

namespace Hadamard.Windmill

def block (i : Fin 6) : Int := 2 * (i.val : Int) - 5

structure Column where
  a : Fin 6
  b : Fin 6
  c : Fin 6
  d : Fin 6
  e : Int
  f : Int

def residual (a b c d e f : Int) : Int :=
  let v := 3*(a+b) + 5*e
  let u := v + 3*(c+d) + 5*f
  let q := 3*(a^2+b^2+c^2+d^2) + 10
  7225*(145*(q-60) - 5*(30-v)^2) - 5*(145*u - 5*(30-v))^2

def admissible (p : Column) : Prop :=
  (p.e = -1 ∨ p.e = 1) ∧ (p.f = -1 ∨ p.f = 1) ∧
  residual (block p.a) (block p.b) (block p.c) (block p.d) p.e p.f = 0

def tail (p : Column) := block p.c + block p.d

set_option maxHeartbeats 12000000 in
theorem separation (p : Column) (hp : admissible p) :
    tail p + p.e * tail p ≥ 0 := by
  have check : ∀ c d : Fin 6, block c + block d < 0 →
      ∀ a b : Fin 6, residual (block a) (block b) (block c) (block d) 1 (-1) ≠ 0 ∧
        residual (block a) (block b) (block c) (block d) 1 1 ≠ 0 := by
    unfold residual block
    decide +kernel
  obtain ⟨he, hf, h⟩ := hp
  rcases he with he|he
  · simp [he]; omega
  · rw [he] at h ⊢
    simp only [Int.one_mul]
    by_cases neg : tail p < 0
    · have bad := check p.c p.d neg p.a p.b
      rcases hf with hf|hf <;> rw [hf] at h <;> simp [h] at bad
    · omega

theorem aggregate (ps : List Column) (h : ∀ p ∈ ps, admissible p) :
    (ps.map tail).sum + (ps.map (fun p => p.e * tail p)).sum ≥ 0 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have step := separation p (h p (by simp))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem imnegsible (ps : List Column) (h : ∀ p ∈ ps, admissible p)
    (hub : (ps.map tail).sum = -10)
    (cross : (ps.map (fun p => p.e * tail p)).sum = -10) : False := by
  have := aggregate ps h
  omega

end Hadamard.Windmill

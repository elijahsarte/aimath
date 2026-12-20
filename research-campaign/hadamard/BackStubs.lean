import Init

/- OpenAI Codex. Each subset of senders may be chosen independently. -/
namespace Hadamard.BackStubs

def extra (k : Nat) (loads : List Nat) : Nat :=
  (loads.map fun n => n-k).sum

def bound (k : Nat) (caps : List Nat) : Nat :=
  (caps.map fun n => min n k).sum

inductive Fits : List Nat → List Nat → List Nat → Prop
  | nil : Fits [] [] []
  | step {a b c : Nat} {xs ys zs : List Nat} :
      a ≤ b → a ≤ c → Fits xs ys zs → Fits (a::xs) (b::ys) (c::zs)

theorem subset {xs ys zs : List Nat} (h : Fits xs ys zs) (k : Nat) :
    xs.sum - bound k ys ≤ extra k zs := by
  induction h with
  | nil => simp [bound,extra]
  | step h₁ h₂ _ ih =>
    simp only [bound,extra,List.sum_cons,List.map_cons] at *
    omega

def collisions (zs : List Nat) : Nat :=
  (zs.map fun n => n*(n-1)/2).sum

theorem count (zs : List Nat) (small : ∀ z ∈ zs, z ≤ 4) :
    collisions zs = extra 1 zs + extra 2 zs + extra 3 zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hz : z ≤ 4 := small z (by simp)
    have step := ih (fun v hv => small v (by simp [hv]))
    have eq : z*(z-1)/2 = z-1 + (z-2) + (z-3) := by
      have cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      rcases cases with h|h|h|h|h <;> subst z <;> decide
    simp only [collisions,extra,List.sum_cons,List.map_cons] at step ⊢
    omega

theorem independent {xs ys us vs ps qs zs : List Nat}
    (small : ∀ z ∈ zs, z ≤ 4)
    (h : Fits xs ys zs) (g : Fits us vs zs) (l : Fits ps qs zs) :
    (xs.sum-bound 1 ys) + (us.sum-bound 2 vs) + (ps.sum-bound 3 qs)
    ≤ collisions zs := by
  rw [count zs small]
  exact Nat.add_le_add (Nat.add_le_add (subset h 1) (subset g 2)) (subset l 3)

#print axioms subset
#print axioms count
#print axioms independent
end Hadamard.BackStubs

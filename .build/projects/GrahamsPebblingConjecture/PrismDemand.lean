import PrismSeed

namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : V} {p : ℕ}

def ceilingMass (C : Config V) := ∑ x, (C x + 1) / 2
def pairMass (C : Config V) := ∑ x, C x / 2

omit [Fintype V] in
def across (G : SimpleGraph V) (r : V) (C : Config V) (k : ℕ) :=
  Produces (withClique G Bool) (layer true C) (pile (r,false) k)

theorem withdraw_pairs {C Q : Config V} {k : ℕ}
    (fit : ∀ x, Q x ≤ C x / 2) (route : Solvable G Q r)
    (fail : ¬ across G r C (k+1)) :
    ∃ D : Config V, ceilingMass D + (∑ x, Q x) = ceilingMass C ∧
      (∀ x, D x / 2 + Q x = C x / 2) ∧ ¬ across G r D k := by
  let D : Config V := fun x => C x - 2 * Q x
  refine ⟨D,?_,?_,?_⟩
  · unfold ceilingMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by have := fit x; unfold D; omega
  · intro x
    have := fit x
    unfold D
    omega
  · intro smaller
    have eq : D + (Q + Q) = C := by
      ext x
      have := fit x
      simp only [D,Pi.add_apply]
      omega
    have send := compress_legal G (layer true (Q + Q)) false
    have dest : compressed (layer true (Q + Q)) false = Q := by
      ext x
      simp [compressed,sent,layer]
      omega
    rw [dest] at send
    have good := route.layer (⊤ : SimpleGraph Bool) false
    rw [layer_pile] at good
    have combine := Produces.add smaller (send.trans good)
    have join : pile (r,false) k + pile (r,false) 1 = pile (r,false) (k+1) := by
      ext x
      by_cases h : x = (r,false) <;> simp [pile,h]
    rw [← layer_add,eq,join] at combine
    exact fail combine

omit [DecidableEq V] in
theorem expensive_pair_mass (C : Config V) :
    ceilingMass C ≤ pairMass C + Fintype.card V := by
  have h := sum_le_sum (s := univ) (f := fun x => (C x + 1)/2)
    (g := fun x => C x / 2 + 1) (fun x _ => by omega)
  simpa [sum_add_distrib,ceilingMass,pairMass] using h

theorem across_exception {S : Finset V} {a : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (profile : ∀ D : Config V, p < ceilingMass D → ¬ across G r D 1 →
      ceilingMass D = p+1 ∧ a ≤ pairMass D ∧ ∀ x, 2 ≤ D x → x ∈ S)
    (k : ℕ) (C : Config V) (large : (k+1)*p < ceilingMass C)
    (fail : ¬ across G r C (k+1)) :
    ceilingMass C = (k+1)*p+1 ∧ k*p+a ≤ pairMass C ∧ ∀ x, 2 ≤ C x → x ∈ S := by
  induction k generalizing C with
  | zero => simpa using profile C (by simpa using large) fail
  | succ k ih =>
    have order := order_le_rooted_sufficient r base
    have bound := expensive_pair_mass C
    rw [Nat.succ_mul] at large ⊢
    have many : p < pairMass C := by
      have hmul : p ≤ (k+1)*p := Nat.le_mul_of_pos_left p (Nat.succ_pos k)
      omega
    obtain ⟨Q,le,mass⟩ := subconfig_of_size (fun x => C x / 2) p many.le
    obtain ⟨D,cost,split,bad⟩ := withdraw_pairs (Q := Q) le (base Q mass.ge) fail
    obtain ⟨exactCost,minPairs,_⟩ := ih D (by omega) bad
    have total := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => split x)
    rw [sum_add_distrib,mass] at total
    change pairMass D + p = pairMass C at total
    refine ⟨by omega,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    intro x hx
    let stock := fun y => C y / 2 - pile x 1 y
    have count : (∑ y, stock y) + 1 = pairMass C := by
      have one : (∑ y, pile x 1 y) = 1 := by simp [pile]
      rw [← one,← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      by_cases e : y = x <;> simp [stock,pile,e]
      omega
    obtain ⟨R,fits,used⟩ := subconfig_of_size stock p (by omega)
    have lr (y : V) : R y ≤ C y / 2 := (fits y).trans (Nat.sub_le _ _)
    obtain ⟨E,paid,remain,miss⟩ := withdraw_pairs lr (base R used.ge) fail
    have keep : R x ≤ C x / 2 - 1 := by simpa [stock,pile] using fits x
    exact (ih E (by omega) miss).2.2 x (by have := remain x; omega)

theorem across_large {S : Finset V} {a c : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (profile : ∀ D : Config V, p < ceilingMass D → ¬ across G r D 1 →
      ceilingMass D = p+1 ∧ a ≤ pairMass D ∧ ∀ x, 2 ≤ D x → x ∈ S)
    (cheap : ∀ x ∈ S, Solvable G (pile x c) r) (discount : c < p)
    (k : ℕ) (many : S.card * (c-1) < (k+1)*p+a)
    (C : Config V) (large : (k+1+1)*p < ceilingMass C) :
    across G r C (k+1+1) := by
  by_contra fail
  obtain ⟨eq,lower,loc⟩ := across_exception base profile (k+1) C large fail
  have stack : ∃ x ∈ S, c ≤ C x / 2 := by
    by_contra! small
    have sum : pairMass C = ∑ x ∈ S, C x / 2 := by
      apply (sum_subset (subset_univ S) ?_).symm
      intro x _ hx
      have h := mt (loc x) hx
      omega
    have bound := sum_le_sum (s := S) (f := fun x => C x / 2) (g := fun _ => c-1)
      (fun x hx => by have := small x hx; omega)
    rw [sum_const,smul_eq_mul,← sum] at bound
    omega
  obtain ⟨x,hx,enough⟩ := stack
  have fits (y : V) : pile x c y ≤ C y / 2 := by
    by_cases e : y = x <;> simp [pile,e,enough]
  obtain ⟨D,cost,bad⟩ := withdraw_pairs fits (cheap x hx) fail
  have size : (∑ y, pile x c y) = c := by simp [pile]
  rw [Nat.succ_mul] at large
  have h := (across_exception base profile k D (by omega) bad.2).1
  omega

end Pebbling
#print axioms Pebbling.across_large

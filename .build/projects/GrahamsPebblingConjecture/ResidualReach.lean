import IntegerFlowCuts
namespace Pebbling.Transport
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def Fits (c f : V → V → ℤ) := ∀ u v, 0 ≤ f u v ∧ f u v ≤ c u v

def unit (a v : V) : ℤ := if v = a then 1 else 0

def Region (c f : V → V → ℤ) (s : V) (S : Finset V) :=
  s ∈ S ∧ ∀ x ∈ S, ∃ g, Fits c g ∧
    (∀ v, netFlow g v = netFlow f v + unit s v - unit x v) ∧
    (∀ u v, u ∉ S ∨ v ∉ S → g u v = f u v)

def change (g : V → V → ℤ) (x y : V) (d : ℤ) (u v : V) :=
  g u v + if u = x ∧ v = y then d else 0

theorem delta (g : V → V → ℤ) (x y v : V) (d : ℤ) :
    netFlow (change g x y d) v = netFlow g v +
      (if v = x then d else 0) - (if v = y then d else 0) := by
  have a : (∑ w, if v = x ∧ w = y then d else 0) = if v = x then d else 0 := by
    by_cases e : v = x <;> simp [e]
  have b : (∑ w, if w = x ∧ v = y then d else 0) = if v = y then d else 0 := by
    by_cases e : v = y <;> simp [e]
  simp only [netFlow,change,sum_add_distrib,a,b]
  omega

theorem extend {c f : V → V → ℤ} {s x y : V} {S : Finset V}
    (reg : Region c f s S) (hx : x ∈ S) (hy : y ∉ S)
    (free : f x y < c x y ∨ 0 < f y x) : Region c f s (insert y S) := by
  refine ⟨mem_insert_of_mem reg.1,?_⟩
  intro z hz
  rcases mem_insert.mp hz with eq|old
  · subst z
    obtain ⟨g,fit,bal,off⟩ := reg.2 x hx
    have gx := off x y (Or.inr hy)
    have gy := off y x (Or.inl hy)
    rcases free with up|down
    · refine ⟨change g x y 1,?_,?_,?_⟩
      · intro a b
        unfold change
        have := fit a b
        split
        · rename_i h; rcases h with ⟨rfl,rfl⟩; omega
        omega
      · intro v; rw [delta,bal]; unfold unit; split_ifs <;> omega
      intro a b h
      have sep : a ∉ S ∨ b ∉ S := by simp at h; tauto
      have ne : ¬ (a=x ∧ b=y) := by rintro ⟨rfl,rfl⟩; simp [hx] at h
      simp [change,ne,off a b sep]
    refine ⟨change g y x (-1),?_,?_,?_⟩
    · intro a b
      unfold change
      have := fit a b
      split
      · rename_i h; rcases h with ⟨rfl,rfl⟩; omega
      omega
    · intro v; rw [delta,bal]; unfold unit; split_ifs <;> omega
    intro a b h
    have sep : a ∉ S ∨ b ∉ S := by simp at h; tauto
    have ne : ¬ (a=y ∧ b=x) := by rintro ⟨rfl,rfl⟩; simp [hx] at h
    simp [change,ne,off a b sep]
  obtain ⟨g,fit,bal,off⟩ := reg.2 z old
  exact ⟨g,fit,bal,fun a b h => off a b (by simp at h; tauto)⟩

end Pebbling.Transport
#print axioms Pebbling.Transport.extend

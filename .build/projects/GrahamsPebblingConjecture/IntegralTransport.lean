import ResidualReach
import Mathlib.Data.Finset.Max
namespace Pebbling.Transport
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def Sends (c : V → V → ℤ) (s t : V) (k : ℕ) :=
  ∃ f, Fits c f ∧ ∀ v, netFlow f v = (if v=s then (k:ℤ) else 0) -
    (if v=t then (k:ℤ) else 0)

theorem augment {c f : V → V → ℤ} (fit : Fits c f) (s t : V) :
    (∃ g, Fits c g ∧ ∀ v, netFlow g v = netFlow f v + unit s v - unit t v) ∨
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧
      (∑ v ∈ S,netFlow f v) = ∑ v ∈ S, ∑ u ∈ Sᶜ,c v u := by
  classical
  have start : Region c f s {s} := by
    refine ⟨mem_singleton_self _,?_⟩
    intro x h
    rw [mem_singleton] at h
    subst x
    exact ⟨f,fit,by simp,fun _ _ _ => rfl⟩
  let L := univ.filter (Region c f s)
  obtain ⟨S,hS,top⟩ := exists_max_image L card
    (show L.Nonempty from ⟨_,mem_filter.mpr ⟨mem_univ _,start⟩⟩)
  have reg := (mem_filter.mp hS).2
  by_cases hit : t ∈ S
  · obtain ⟨g,h,b,_⟩ := reg.2 t hit
    exact Or.inl ⟨g,h,b⟩
  right
  refine ⟨S,reg.1,hit,?_⟩
  apply (residual_cut_saturation f c S (fun u v => (fit u v).1) (fun u v => (fit u v).2)).mpr
  intro v hv u hu
  have out := mem_compl.mp hu
  have sat : ¬ (f v u < c v u ∨ 0 < f u v) := by
    intro free
    have le := top _ (mem_filter.mpr ⟨mem_univ _,extend reg hv out free⟩)
    rw [card_insert_of_notMem out] at le
    omega
  have := fit v u
  have := fit u v
  omega

theorem integral (c : V → V → ℤ) (nonneg : ∀ u v, 0 ≤ c u v) (s t : V) (k : ℕ)
    (cuts : ∀ S : Finset V, s ∈ S → t ∉ S → (k:ℤ) ≤ ∑ v ∈ S, ∑ u ∈ Sᶜ,c v u) :
    Sends c s t k := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0,fun u v => ⟨le_rfl,nonneg u v⟩,?_⟩
    simp [netFlow]
  | succ k ih =>
    obtain ⟨f,fit,bal⟩ := ih (fun S a b => by have := cuts S a b; omega)
    rcases augment fit s t with ⟨g,h,b⟩|⟨S,hs,ht,b⟩
    · refine ⟨g,h,?_⟩
      intro v
      rw [b,bal]
      unfold unit
      split_ifs <;> omega
    have le := cuts S hs ht
    rw [← b] at le
    simp [bal,sum_sub_distrib,hs,ht] at le

end Pebbling.Transport
#print axioms Pebbling.Transport.integral

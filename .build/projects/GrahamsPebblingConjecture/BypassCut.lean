import RelayCut
import WaveBarrier
import WaveSend
namespace Pebbling
open Finset SimpleGraph Transport
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Bypass (G : SimpleGraph V) (r x a b : V) (K L : Config V) : Prop where
  base : ∀ D : Config V, Fintype.card V+1 ≤ ∑ z,D z → Solvable G D r
  ab : a ≠ b
  xa : LastTwo G r x a
  xb : LastTwo G r x b
  total : (∑ z,K z) = 5
  donors : ∀ z, 0 < K z → G.Adj z x ∧ Deep G r z
  full : ∀ z, z ≠ r → z ∉ ({a,b} : Finset V) → z ≠ x → 0 < L z
  bad : ¬ Produces G ((L+pile x 1)+(K+K)) (pile r 2)

namespace Bypass
variable {G : SimpleGraph V} {r x a b : V} {K L : Config V}
    (h : Bypass G r x a b K L)
include h

theorem hold (i : V) (hi : 0 < K i) :
    ¬ Solvable G (L+pile x 1+pile i 1) r := by
  intro yes
  let U := K-pile i 1
  have eq : U+pile i 1 = K := by
    ext z
    by_cases e : z = i
    · subst z; simp [U,pile]; omega
    simp [U,e,pile]
  have size := congrArg (fun T : Config V => ∑ z,T z) eq
  have count : (∑ z,U z) = 4 := by
    rw [h.total] at size
    simp [Pi.add_apply,sum_add_distrib,pile] at size
    omega
  have step := wave_send (U := U) (fun z hz =>
    (h.donors z (hz.trans_le (Nat.sub_le (K z) _))).1)
  rw [count] at step
  have pay := yes.add (step.trans (wave_four h.xa))
  rw [RootTree.join_pile] at pay
  apply h.bad
  refine (Produces.of_le ?_).trans pay
  intro z
  have t := congrFun eq z
  simp only [Pi.add_apply] at t ⊢
  omega

theorem paths [DecidableRel G.Adj] :
    Sends (capacity G K L {a,b}) src dst 2 := by
  by_contra no
  obtain ⟨R,B,cost,small,sep⟩ := thin no
  have ex : ∃ i ∈ R, 0 < K i := by
    by_contra! empty
    have zero : (∑ i ∈ R,K i) = 0 := sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (empty i hi)
    have sum := sum_add_sum_compl R K
    rw [h.total] at sum
    omega
  obtain ⟨i,inside,hi⟩ := ex
  obtain ⟨ix,deep⟩ := h.donors i hi
  let A : Finset V := {a,b}
  let X := insert x (B \ (insert r A ∪ R))
  have xr : x ≠ r := fun eq => deep.2.1 (eq ▸ ix)
  have xa := h.xa.1.ne
  have xb := h.xb.1.ne
  have out : x ∉ R := fun e => (sep x e a h.xa.1).1 (by simp)
  have apart : Disjoint R X := by
    rw [Finset.disjoint_left]
    intro z hz
    simp [X,hz,show z ≠ x from fun eq => out (eq ▸ hz)]
  have ir : i ∉ A := by
    simp [A,show i ≠ a from fun eq => deep.2.1 (eq.symm ▸ h.xa.2.1),
      show i ≠ b from fun eq => deep.2.1 (eq.symm ▸ h.xb.2.1)]
  let P := L+pile x 1+pile i 1
  have full (v) (vr : v ≠ r) (va : v ∉ A) : 0 < P v := by
    by_cases vx : v = x
    · subst v; simp [P,pile]
    have := h.full v vr va vx
    simp only [P,Pi.add_apply]; omega
  have pair : 2 ≤ P i := by
    have := h.full i deep.1 ir ix.ne
    simp [P,pile,ix.ne]; omega
  have live : Produces G P (pile i 2) := by
    apply Produces.of_le
    intro z
    by_cases e : z = i <;> simp [pile,e,pair]
  apply wave_barrier full pair (h.hold i hi) inside live _ _ apart _ _ _ h.base
  · simp [X,A,h.xa.2.1.ne.symm,h.xb.2.1.ne.symm,xr.symm]
  · rw [Finset.disjoint_left]
    intro z hz
    have nx : z ≠ x := fun e => (show x ∉ A by simp [A,xa,xb]) (e ▸ hz)
    simp [X,nx,hz]
  · have card := card_insert_le x (B \ (insert r A ∪ R))
    have sub := card_le_card (sdiff_subset (s := B) (t := insert r A ∪ R))
    have ca : A.card ≤ 2 := card_le_two
    unfold X
    omega
  · intro u hu v e vr
    obtain ⟨va,alt⟩ := sep u hu v e
    refine ⟨va,?_⟩
    by_cases vR : v ∈ R
    · exact Or.inl vR
    by_cases vx : v = x
    · exact Or.inr (mem_insert.mpr (Or.inl vx))
    have vb := (alt.resolve_left vR).resolve_left (h.full v vr va vx).ne'
    exact Or.inr (mem_insert_of_mem (mem_sdiff.mpr ⟨vb,by simp [vr,show v ∉ A from va,vR]⟩))
  simp only [mem_insert,mem_union,not_or]
  exact ⟨deep.1,ir,Finset.disjoint_left.mp apart inside⟩

end Bypass
end Pebbling
#print axioms Pebbling.Bypass.paths

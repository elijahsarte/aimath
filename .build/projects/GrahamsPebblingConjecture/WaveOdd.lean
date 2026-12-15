import WaveProfile
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i x y a b : V} {C : Config V}

theorem LongFailure.no_split (h : LongFailure G r (Fintype.card V+1) C)
    (ways : TwoLong G r) (eq : ceilingMass C = Fintype.card V+1+1)
    (odd : ∀ z, C z = 0 ∨ C z%2 = 1)
    (hi : 2 ≤ C i) (xy : x ≠ y) (ab : a ≠ b) (ix : G.Adj i x) (iy : G.Adj i y)
    (w : LastTwo G r x a) (s : LastTwo G r y b) : False := by
  obtain ⟨size,zeros⟩ := h.three_zeros ways hi ab ⟨x,ix,w⟩ ⟨y,iy,s⟩
  have count : (∑ z,C z/2) = 5 := by
    have total := RootTree.mass_decompose C
    unfold pairMass at total
    omega
  let U : Config V := fun z => C z/2 - pile i 1 z
  have split (z) : U z + pile i 1 z = C z/2 := by
    by_cases e : z = i
    · subst z; simp [U,pile]; omega
    simp [U,pile,e]
  have four := sum_congr (s₁ := univ) rfl fun z _ => split z
  rw [sum_add_distrib,count,show (∑ z,pile i 1 z) = 1 by simp [pile]] at four
  let P := C-(U+U)
  have point (z) : P z = C z-(U z+U z) := rfl
  have enough (z) (pos : 0 < U z) : 2 ≤ C z := by
    have := split z
    omega
  apply h.fail
  apply wave_force (U := U) (P := P) h.base w s (h.deep hi) ix iy xy
  · intro z zr za zb
    have nz : C z ≠ 0 := by simp [zeros,zr,za,zb]
    have := odd z
    have := split z
    rw [point]
    omega
  · have := split i
    simp [pile] at this
    rw [point]
    omega
  · omega
  · intro z p
    exact h.shared (by omega) hi ix w z (enough z p) (h.both ways zeros z (enough z p))
  · intro z p
    exact h.shared (by omega) hi iy s z (enough z p)
      (h.both ways (a := b) (b := a) (by intro l; rw [zeros]; tauto) z (enough z p))
  intro z
  change P z + (U z+U z) ≤ C z
  rw [point]
  have := split z
  omega

theorem split_long_odd (split : SplitLong G r)
    (base : ∀ D : Config V, Fintype.card V+1 ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : Fintype.card V+1 < ceilingMass Q) : Produces G Q (pile r 2) := by
  by_contra fail
  obtain ⟨B,mass,no,live⟩ := odd_minimal Q big fail
  obtain ⟨D,h,eq,par⟩ := long_profile
    (show LongFailure G r (Fintype.card V+1) B from ⟨base,mass,no,live⟩)
  have ways : TwoLong G r := by
    intro z deep
    obtain ⟨x,y,a,b,_,ab,u,v,w,s⟩ := split z deep
    exact ⟨a,b,ab,⟨x,u,w⟩,⟨y,v,s⟩⟩
  have := h.floor
  obtain ⟨i,_,hi,_⟩ := pair_units (C := D) (by omega)
  obtain ⟨x,y,a,b,xy,ab,u,v,w,s⟩ := split i (h.deep hi)
  exact h.no_split ways eq par hi xy ab u v w s

end Pebbling
#print axioms Pebbling.LongFailure.no_split
#print axioms Pebbling.split_long_odd

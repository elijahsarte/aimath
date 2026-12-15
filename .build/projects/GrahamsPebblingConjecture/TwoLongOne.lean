import WaveOdd
import BypassPay
namespace Pebbling
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {p : ℕ}

theorem long_plus_one (ways : TwoLong G r)
    (base : ∀ D : Config V, Fintype.card V+1 ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : Fintype.card V+1 < ceilingMass Q) :
    Produces G Q (pile r 2) := by
  by_contra no
  obtain ⟨B,mass,fail,live⟩ := odd_minimal Q big no
  obtain ⟨C,h,eq,odd⟩ := long_profile
    (show LongFailure G r (Fintype.card V+1) B from ⟨base,mass,fail,live⟩)
  have := h.floor
  obtain ⟨i,_,hi,_⟩ := pair_units (C := C) (by omega)
  obtain ⟨a,b,ab,⟨x,ix,w⟩,⟨y,iy,s⟩⟩ := ways i (h.deep hi)
  have same : x = y := by
    by_contra xy
    exact h.no_split ways eq odd hi xy ab ix iy w s
  subst y
  obtain ⟨size,zeros⟩ := h.three_zeros ways hi ab ⟨x,ix,w⟩ ⟨x,ix,s⟩
  let K (z : V) := C z/2
  let L (z : V) := if z = x then 0 else C z%2
  have total : (∑ z,K z) = 5 := by
    have count := RootTree.mass_decompose C
    unfold pairMass at count
    unfold K
    omega
  apply Bypass.impossible (K := K) (L := L) (r := r) (x := x) (G := G) (a := a) (b := b)
  refine ⟨base,ab,w,s,total,?_,?_,?_⟩
  · intro z hz
    have pair : 2 ≤ C z := by unfold K at hz; omega
    exact ⟨h.shared (by omega) hi ix w z pair (h.both ways zeros z pair),h.deep pair⟩
  · intro z zr za zx
    simp at za
    have nz : C z ≠ 0 := by simp [zeros,zr,za]
    simp [L,zx,(odd z).resolve_left nz]
  intro win
  apply h.fail
  refine (Produces.of_le ?_).trans win
  intro z
  have pos := h.live i hi x ix
  have := odd x
  by_cases e : z = x
  · subst z
    simp [L,K,pile]; omega
  simp [L,K,pile,e]; omega

theorem long_slack (ways : TwoLong G r) (slack : Fintype.card V < p)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : p < ceilingMass Q) :
    Produces G Q (pile r 2) := by
  by_cases large : Fintype.card V+2 ≤ p
  · exact two_long_odd ways large base Q big
  have eq : p = Fintype.card V+1 := by omega
  subst p
  exact long_plus_one ways base Q big

end Pebbling
#print axioms Pebbling.long_plus_one
#print axioms Pebbling.long_slack

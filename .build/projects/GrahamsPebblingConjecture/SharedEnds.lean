import ThreeGates
import OrderFork
import OrderPay
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r : V} {C : Config V}

theorem shared_ends (h : LongFailure G r (Fintype.card V) C)
    (five : pairMass C = 5) (A : Finset V) (non : A.Nonempty) (card : A.card ≤ 3)
    (full : ∀ z, z ≠ r → z ∉ A → 0 < C z%2)
    (common : ∀ i, 2 ≤ C i → ∀ a ∈ A, LongWay G r i a) : False := by
  classical
  have count : (∑ z,C z/2) = 5 := five
  have any : ∃ i, 2 ≤ C i := by
    by_contra! none
    have zero := sum_eq_zero (s := univ) (f := fun z => C z/2) fun i _ => by
      have := none i
      omega
    omega
  obtain ⟨i,hi⟩ := any
  let X := univ.filter (fun x => G.Adj i x ∧ ∃ a ∈ A, LastTwo G r x a)
  have use (x) (hx : x ∈ X) := (mem_filter.mp hx).2
  have reach (j) (hj : 2 ≤ C j) (x) (hx : x ∈ X) : G.Adj j x := by
    obtain ⟨ix,a,ha,w⟩ := use x hx
    have := RootTree.mass_decompose C
    have big := h.big
    exact h.common (by omega) hi ix w j hj (common j hj a ha)
  have bound : X.card ≤ 2 := by
    by_contra! many
    apply three_gates h five X many reach
    intro x hx
    obtain ⟨_,a,_,w⟩ := use x hx
    exact ⟨a,w⟩
  obtain ⟨a,ha⟩ := non
  obtain ⟨x,ix,w⟩ := common i hi a ha
  have hx : x ∈ X := mem_filter.mpr ⟨mem_univ _,ix,a,ha,w⟩
  by_cases extra : (X.erase x).Nonempty
  · obtain ⟨y,hy⟩ := extra
    obtain ⟨yx,hy⟩ := mem_erase.mp hy
    obtain ⟨iy,b,_,s⟩ := use y hy
    have cover (z) (hz : z ∈ A) : LastTwo G r x z ∨ LastTwo G r y z := by
      obtain ⟨u,iu,t⟩ := common i hi z hz
      have hu : u ∈ X := mem_filter.mpr ⟨mem_univ _,iu,z,hz,t⟩
      have eq : ({y,x} : Finset V) = X := eq_of_subset_of_card_le
        (insert_subset hy (singleton_subset_iff.mpr hx)) (by simpa [yx] using bound)
      rw [← eq] at hu
      simp at hu
      rcases hu with rfl|rfl <;> tauto
    let U : Config V := fun z => C z/2 - pile i 1 z
    have split (z) : U z + pile i 1 z = C z/2 := by
      by_cases e : z = i
      · subst z; simp [U,pile]; omega
      simp [U,pile,e]
    have four := sum_congr (s₁ := univ) rfl fun z _ => split z
    rw [sum_add_distrib,count,show (∑ z,pile i 1 z) = 1 by simp [pile]] at four
    let P := C-(U+U)
    have point (z) : P z = C z-(U z+U z) := rfl
    have ci (z) (hz : 0 < U z) : 2 ≤ C z := by have := split z; omega
    apply h.fail
    apply order_fork (P := P) (U := U) h.base w s (h.deep hi) ix iy yx.symm A card cover
    · intro z zr za
      have := full z zr za
      have := split z
      rw [point]
      omega
    · have := split i
      simp [pile] at this
      rw [point]
      omega
    · omega
    · exact fun z hz => reach z (ci z hz) x hx
    · exact fun z hz => reach z (ci z hz) y hy
    intro z
    have := split z
    simp only [Pi.add_apply,point]
    omega
  have last (z) (hz : z ∈ A) : LastTwo G r x z := by
    obtain ⟨u,iu,t⟩ := common i hi z hz
    have hu : u ∈ X := mem_filter.mpr ⟨mem_univ _,iu,z,hz,t⟩
    have eq : u = x := Classical.byContradiction fun ne => extra ⟨u,mem_erase.mpr ⟨ne,hu⟩⟩
    exact eq ▸ t
  let L (z : V) := if z = x then 0 else C z%2
  apply OrderBypass.impossible (G := G) (r := r) (K := fun z => C z/2) (L := L) (x := x) (A := A)
  refine ⟨h.base,⟨a,ha⟩,card,last,count,?_,?_,?_⟩
  · intro z hz
    exact ⟨reach z (by omega) x hx,h.deep (by omega)⟩
  · intro z zr za zx
    simpa [L,zx] using full z zr za
  intro win
  apply h.fail
  refine (Produces.of_le ?_).trans win
  intro z
  have pos := h.live i hi x ix
  have xr : x ≠ r := fun e => (h.deep hi).2.1 (e ▸ ix)
  have xn : x ∉ A := fun m => (last x m).1.ne rfl
  have := full x xr xn
  by_cases e : z = x
  · subst z; simp [L,pile]; omega
  simp [L,pile,e]; omega

end Pebbling
#print axioms Pebbling.shared_ends

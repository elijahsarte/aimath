import ThirdTower

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d j n b : ℕ}
    [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]

def ThirdClosed (H : SimpleGraph I) [DecidableRel H.Adj] (t : I) (n b d j : ℕ) :=
  Fintype.card I = n*5^j ∧ ∃ p, ThirdTower H t p (d+2*j) ∧
    p+slopeSaving (d+5) j+4*n*4^j = b*4^j+4*n*5^j

omit [DecidableRel (G □ H).Adj] in
theorem ThirdClosed.start (h : ThirdTower H t b d) :
    ThirdClosed H t (Fintype.card I) b d 0 := by
  refine ⟨by simp,b,by simpa using h,by simp [slopeSaving]⟩

theorem ThirdClosed.step (h : ThirdClosed H t n b d j) (f : Row.Frame G r) :
    ThirdClosed (G □ H) (r,t) n b d (j+1) := by
  obtain ⟨order,p,tower,eq⟩ := h
  refine ⟨by rw [Fintype.card_prod,f.order,order,pow_succ,← Nat.mul_assoc n (5^j),Nat.mul_comm 5],
    4*p+4*Fintype.card I-(d+2*j+5),?_,?_⟩
  · rw [show d+2*(j+1) = d+2*j+2 by omega]
    exact tower.step f
  have high := tower.high
  rw [order] at high ⊢
  rw [slopeSaving,pow_succ,pow_succ,← Nat.mul_assoc (4*n) (4^j),← Nat.mul_assoc b,
    ← Nat.mul_assoc (4*n) (5^j)]
  rw [Nat.mul_assoc 4 n (5^j)] at eq ⊢
  omega

end Pebbling
#print axioms Pebbling.ThirdClosed.start
#print axioms Pebbling.ThirdClosed.step

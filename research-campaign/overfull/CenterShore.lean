import Std

namespace OverfullShore

-- OpenAI Codex. Arithmetic core of the close-cut argument.
theorem endpoint (a b s : Nat) (lo : a ≤ s) (hi : s ≤ b) :
    a*b ≤ s*(a+b-s) := by
  have eq' : b = (b-s)+s := by omega
  have e : a+b-s = a+(b-s) := by omega
  rw [e, Nat.mul_add, Nat.mul_comm s a]
  have h : a*b = a*(b-s)+a*s := by rw [← Nat.mul_add, ← eq']
  have := Nat.mul_le_mul_right (b-s) lo
  omega

theorem relevant_shore (k j s : Nat) (j2 : 2 ≤ j) (large : 6*j+5 ≤ k)
    (two : 2 ≤ s) (bound : s*(k-1-s) ≤ k+2*j-1) : k-2 ≤ s := by
  apply Classical.byContradiction
  intro smaller
  have edge := endpoint 2 (k-3) s two (by omega)
  rw [show 2+(k-3) = k-1 by omega] at edge
  omega

theorem center_shore (k j s c : Nat) (j2 : 2 ≤ j)
    (large : 6*j+5 ≤ k) (close : c ≤ 2*j+7) (lo : k-2 ≤ s)
    (total : s*(k+1-s) ≤ k+2*j+c) :
    k ≤ s ∨ (k = 17 ∧ j = 2 ∧ s = 16) := by
  by_cases h : k ≤ s
  · exact Or.inl h
  right
  rcases (show s = k-2 ∨ s = k-1 by omega) with e|e
  · have b : k+1-s = 3 := by omega
    rw [b,Nat.mul_comm] at total
    omega
  have b : k+1-s = 2 := by omega
  rw [b,Nat.mul_comm] at total
  omega

theorem concentrated_ports (k j h cut leftDef rightDef leftPorts rightPorts : Nat)
    (left : k ≤ leftDef+cut) (total : leftDef+rightDef = k+2*j)
    (close : cut ≤ 2*j+7) (ports : leftPorts+rightPorts = k+h)
    (right : rightPorts ≤ rightDef) : k+h ≤ leftPorts+4*j+7 := by
  omega

-- If a shore of odd order r has 17r−11 degree sum, it exceeds the
-- 17-edge-coloring odd-set capacity by exactly three edges.
theorem exceptional_residual_overfull (r : Nat) (large : 19 ≤ r)
    (odd : r % 2 = 1) :
    17*(r/2) < (17*r-11)/2 := by
  omega

theorem center_shore_no_overfull_exception (k j s c r : Nat)
    (j2 : 2 ≤ j) (large : 6*j+5 ≤ k) (close : c ≤ 2*j+7)
    (lo : k-2 ≤ s) (total : s*(k+1-s) ≤ k+2*j+c)
    (largeR : 19 ≤ r) (odd : r % 2 = 1)
    (noOver : (17*r-11)/2 ≤ 17*(r/2)) : k ≤ s := by
  rcases center_shore k j s c j2 large close lo total with h | ⟨hk,hj,hs⟩
  · exact h
  subst k
  subst j
  subst s
  have h := exceptional_residual_overfull r largeR odd
  omega

end OverfullShore
#print axioms OverfullShore.relevant_shore
#print axioms OverfullShore.center_shore
#print axioms OverfullShore.concentrated_ports
#print axioms OverfullShore.exceptional_residual_overfull
#print axioms OverfullShore.center_shore_no_overfull_exception

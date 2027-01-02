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

-- The shore degree identities include each crossing once on each side.
-- The exceptional residual's parity follows from its degree sum.
theorem center_shore_from_counts (k j s c r dW dR eW eR : Nat)
    (j2 : 2 ≤ j) (large : 6*j+5 ≤ k) (close : c ≤ 2*j+7)
    (lo : k-2 ≤ s) (simple : s*(k+1-s) ≤ dW+c)
    (defBudget : dW+dR = k+2*j)
    (countW : 2*eW+dW+c = k*s)
    (countR : 2*eR+dR+c = k*r)
    (noOver : eR ≤ k*(r/2)) : k ≤ s := by
  rcases center_shore k j s c j2 large close lo (by omega) with h | ⟨hk,hj,hs⟩
  · exact h
  subst k
  subst j
  subst s
  have exceptional : eW = 120 ∧ c = 11 ∧ dR = 0 := by omega
  rcases exceptional with ⟨_, hCut, hDef⟩
  rw [hCut, hDef] at countR
  omega

theorem odd_shore_boundary_deficiency (k r c dR eR : Nat)
    (odd : r % 2 = 1)
    (countR : 2*eR+dR+c = k*r)
    (noOver : eR ≤ k*(r/2)) : k ≤ dR+c := by
  have oddR : r = 2*(r/2)+1 := by omega
  have split : k*r = 2*(k*(r/2))+k := calc
    k*r = k*(2*(r/2)+1) := congrArg (k*·) oddR
    _ = 2*(k*(r/2))+k := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm k 2]
  omega

-- A small even shore has an odd complement in the near-tight set.
theorem even_shore_cut_cost (k j s c r dW dR eR : Nat)
    (pos : 1 ≤ s) (small : s ≤ k)
    (even : s % 2 = 0) (oddTotal : (s+r) % 2 = 1)
    (simple : s*(k+1-s) ≤ dW+c)
    (defBudget : dW+dR = k+2*j)
    (countR : 2*eR+dR+c = k*r)
    (noOver : eR ≤ k*(r/2)) : k ≤ 2*j+2*c := by
  have d := odd_shore_boundary_deficiency k r c dR eR (by omega) countR noOver
  have lower := endpoint 1 k s pos small
  rw [Nat.one_mul, Nat.add_comm 1 k] at lower
  omega

-- For a k-vertex shore, m counts its missing clique edges.
-- Each vertex misses at most m neighbors in that shore.
theorem even_center_toggle_outside (k j c m d q : Nat)
    (j2 : 2 ≤ j) (large : 6*j+5 ≤ k) (close : c ≤ 2*j+7)
    (missing : k+2*m ≤ 2*j+2*c)
    (vertex : d+q ≤ 1+m) :
    d+2*q < c+1 := by
  omega

theorem four_remaining_toggles (k j c : Nat)
    (j2 : 2 ≤ j) (large : 6*j+5 ≤ k) (cost : k ≤ 2*j+2*c)
    (four : 4*(c+1) ≤ 8+2*j+2*c) : False := by
  omega

theorem three_remaining_toggles (k j c m : Nat)
    (large : 6*j+5 ≤ k) (missing : k+2*m ≤ 2*j+2*c)
    (three : 3*(c+1) ≤ 6+2*j+2*c) (evenK : k % 2 = 0) :
    k = 6*j+6 ∧ c = 2*j+3 ∧ m = 0 := by
  omega

theorem three_remaining_toggles_no_even_center
    (k j c m h togDef heavyPorts extra qSum : Nat)
    (j2 : 2 ≤ j) (large : 6*j+5 ≤ k) (missing : k+2*m ≤ 2*j+2*c)
    (evenK : k % 2 = 0)
    (toggles : 3*(c+1) ≤ togDef+2*qSum) (crossBudget : qSum ≤ c)
    (defBudget : togDef ≤ heavyPorts+extra) (portBudget : heavyPorts ≤ 6)
    (extraBudget : extra+h ≤ 2*j)
    (avoidance : h = 0 → heavyPorts = 6 → extra = 0) : False := by
  have ⟨_, cut, _⟩ :=
    three_remaining_toggles k j c m large missing (by omega) evenK
  have noExtra := avoidance (by omega) (by omega)
  omega

end OverfullShore
#print axioms OverfullShore.relevant_shore
#print axioms OverfullShore.center_shore
#print axioms OverfullShore.concentrated_ports
#print axioms OverfullShore.exceptional_residual_overfull
#print axioms OverfullShore.center_shore_no_overfull_exception
#print axioms OverfullShore.center_shore_from_counts
#print axioms OverfullShore.odd_shore_boundary_deficiency
#print axioms OverfullShore.even_shore_cut_cost
#print axioms OverfullShore.even_center_toggle_outside
#print axioms OverfullShore.four_remaining_toggles
#print axioms OverfullShore.three_remaining_toggles
#print axioms OverfullShore.three_remaining_toggles_no_even_center

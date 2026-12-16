import Std
namespace OverfullCampaign

/-- Sum twice the interior indicators with alternating signs, starting at v. -/
def balance (v : Int) : List Int → Int
  | [] => 0
  | w :: xs => v + w - balance w xs

def terminal (v : Int) : List Int → Int
  | [] => -v
  | w :: xs => - terminal w xs

theorem endpoint (xs : List Int) (v : Int) :
    balance v xs = v + terminal v xs := by
  induction xs generalizing v with
  | nil => rw [balance,terminal]; omega
  | cons w xs ih =>
    rw [balance,terminal,ih]
    omega

theorem endpoint_bound (xs : List Int) (v : Int)
    (hv : v = 1 ∨ v = -1) (h : ∀ w ∈ xs, w = 1 ∨ w = -1) :
    balance v xs = -2 ∨ balance v xs = 0 ∨ balance v xs = 2 := by
  have last : terminal v xs = 1 ∨ terminal v xs = -1 := by
    induction xs generalizing v with
    | nil => rw [terminal]; omega
    | cons w xs ih =>
      have step := ih w (h w (by simp)) (fun i hi => h i (by simp [hi]))
      rw [terminal]
      omega
  rw [endpoint]
  omega

theorem absorb_deficit (k j s e h d : Nat)
    (before : e+j = k*s) (after : e+k+h+1+d = k*(s+1)) :
    d+h+1 = j := by
  rw [Nat.mul_add,Nat.mul_one] at after
  omega

end OverfullCampaign
#print axioms OverfullCampaign.endpoint
#print axioms OverfullCampaign.endpoint_bound
#print axioms OverfullCampaign.absorb_deficit

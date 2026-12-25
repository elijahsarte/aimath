import Init

namespace Hadamard.Spider

-- Two probes on the shifted matrix: all vertices and body vertices.
structure State where
  d : Int
  e : Int
  r : Int
  t : Int
  w : Int

def merge (p q : State) : State :=
  ⟨p.d*q.d, p.e*q.d+p.d*q.e, p.r*q.d+p.d*q.r, p.t*q.d+p.d*q.t,
   p.w*q.d+p.d*q.w+p.e*q.r+p.r*q.e-2*p.t*q.t⟩

def leg (a b c f : Int) : State :=
  ⟨a*c-b*f-b*c, b*c+a*f-3*b*f, b*c, b*(c-f), b*f⟩

def det (p : State) := p.d+p.r
def num (p : State) := p.e+p.w
def defect (p : State) := p.d*p.w-p.e*p.r+p.t^2

theorem leg_valid (a b c f : Int) : defect (leg a b c f) = 0 := by
  simp only [defect, leg]
  grind

theorem merge_defect (p q : State) :
    defect (merge p q) = defect p*q.d^2 + defect q*p.d^2 := by
  simp only [defect, merge]
  grind

theorem merge_assoc (p q s : State) :
    merge (merge p q) s = merge p (merge q s) := by
  simp only [merge, State.mk.injEq]
  grind

theorem merge_comm (p q : State) : merge p q = merge q p := by
  simp only [merge, State.mk.injEq]
  grind

def run (xs : List State) := xs.foldr merge ⟨1,0,0,0,0⟩

theorem reorder {xs ys : List State} (h : xs.Perm ys) : run xs = run ys := by
  unfold run
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap x y _ => simp only [List.foldr_cons, ← merge_assoc, merge_comm y x]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem valid_run (xs : List State) (h : ∀ p ∈ xs, defect p = 0) :
    defect (run xs) = 0 := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    change defect (merge p (run ps)) = 0
    rw [merge_defect, h p (by simp), ih (by grind)]
    simp

theorem schur (p : State) (a b c f : Int) :
    det (merge p (leg a b c f)) = det p*(a*c-b*f)-p.r*b*c := by
  simp only [det, merge, leg]
  grind

theorem restored (p : State) (h : defect p = 0) :
    det p*p.w = num p*p.r-p.t^2 := by
  unfold defect at h
  unfold det num
  grind

-- Two singular shifted summands cannot be repaired by a rank-one update.
theorem two_singular (p q : State) (hp : p.d = 0) (hq : q.d = 0) :
    det (merge p q) = 0 := by
  simp [det, merge, hp, hq]

theorem singular_example :
    let p := leg (6^4) (4*6^3) (6^3) (3*6^2)
    let q := leg 6 1 6 1
    let z := run [p,q,q]
    p.d = 0 ∧ det z = 156950784 ∧ num z = 177246144 := by
  decide +kernel

def cliqueFoot (m : Nat) := leg 6 1 ((5+(m : Int))*5^(m-1)) (m*5^(m-1) : Int)

theorem peak_score :
    let z := run ([3,3,4,4,4].map cliqueFoot)
    0 < det z ∧ 4*det z-num z = 418569410400390625 := by
  decide +kernel

end Hadamard.Spider

namespace Hadamard.Spider.Thick

-- The probes now indicate bodies and feet separately.
def block (a b c f : Int) : State :=
  ⟨a*c-b*f-b*c, b*c, a*f-b*f, b*f, b*f⟩

def D (p : State) := p.d+p.e+2*p.t-p.w
def N (p : State) := p.e+p.r+2*p.t-p.w
def footMinor (p : State) (c f : Int) := D p*c-p.e*f

theorem block_valid (a b c f : Int) : defect (block a b c f) = 0 := by
  simp only [defect, block]
  grind

theorem restored (p : State) (h : defect p = 0) :
    D p*p.w = N p*p.e-(p.e+p.t-p.w)^2 := by
  unfold defect at h
  unfold D N
  grind

theorem foot_test (p : State) (a b c f : Int) (hb : 0 < b) :
    D p*(block a b c f).e > p.e*(block a b c f).t ↔ 0 < footMinor p c f := by
  have h : D p*(block a b c f).e-p.e*(block a b c f).t = b*footMinor p c f := by
    simp only [block, footMinor]
    grind
  rw [gt_iff_lt, ← Int.sub_pos, h]
  constructor
  · intro hp
    by_cases hpos : 0 < footMinor p c f
    · exact hpos
    have := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt hpos) (Int.le_of_lt hb)
    simp at this
    omega
  · exact Int.mul_pos hb

theorem schur (p : State) (a b c f : Int) :
    D (merge p (block a b c f)) =
      a*footMinor p c f-b*(N p*c-p.w*f) := by
  simp only [D, N, footMinor, merge, block]
  grind

-- One representative per child, with weights 3 on bodies and -5 on feet.
theorem obstruction (k : Int) (hk : 11 ≤ k) :
    k*(6*(3^2+(-5)^2)+(k-1)*(3^2+2*3*(-5))) < 0 := by
  have h : (6*(3^2+(-5)^2)+(k-1)*(3^2+2*3*(-5))) < 0 := by omega
  exact Int.mul_neg_of_pos_of_neg (by omega) h

-- Divide out 5^(m-1) from each clique foot of size m.
def reduced (m : Int) := block 6 1 (5+m) m

def score (i j k : Int) :=
  let p := merge (reduced i) (merge (reduced j) (reduced k))
  4*D p-N p

theorem expansion (i j k : Int) :
    score i j k = 90625+9875*(i+j+k)+840*(i*j+i*k+j*k)+16*i*j*k := by
  simp only [score, reduced, block, merge, D, N]
  grind

theorem balance (i j k : Int) (gap : i+2 ≤ j) (hk : 0 < k) :
    score i j k < score (i+1) (j-1) k := by
  have h : score (i+1) (j-1) k - score i j k = (j-i-1)*(840+16*k) := by
    rw [expansion, expansion]
    grind
  rw [← Int.sub_pos, h]
  exact Int.mul_pos (by omega) (by omega)

theorem balanced_value : score 6 7 7 * 5^17 = 308646392822265625 := by
  decide +kernel

end Hadamard.Spider.Thick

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

-- The context contains all legs except the two being redistributed.
def pairScore (p : State) (i j : Int) :=
  let q := merge p (merge (reduced i) (reduced j))
  4*D q - N q

def slope (p : State) := 48*p.d - 72*p.e - 40*p.r + 144*p.t - 48*p.w

theorem transfer (p : State) (i j h : Int) :
    pairScore p (i+h) (j-h) - pairScore p i j =
      h*(j-i-h)*slope p := by
  simp only [pairScore, slope, D, N, merge, reduced, block]
  grind

-- Each branch controls the full interval, after clearing a real step's
-- positive squared denominator in the determinant difference.
theorem interval_sign (a b c : Int)
    (h : (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ 0 ≤ b ∧ c ≤ 0)) :
    0 ≤ a*b*c := by
  rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact Int.mul_nonneg (Int.mul_nonneg ha hb) hc
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (Int.mul_nonpos_of_nonpos_of_nonneg ha hb) hc

theorem exchange (p : State) (i j : Int) (hi : 2 ≤ i) (gap : i+2 ≤ j) :
    pairScore p i j < pairScore p (i+1) (j-1) ∨
    (pairScore p i j ≤ pairScore p 1 (j+i-1) ∧
      i^2+j^2 < 1+(j+i-1)^2) := by
  by_cases h : 0 < slope p
  · left
    rw [← Int.sub_pos, transfer]
    exact Int.mul_pos (by omega) h
  right
  constructor
  · have e := transfer p i j (1-i)
    rw [show i+(1-i) = 1 by omega, show j-(1-i) = j+i-1 by omega] at e
    have hn : 0 ≤ (1-i)*(j-i-(1-i))*slope p :=
      interval_sign _ _ _ (.inr ⟨by omega, by omega, by omega⟩)
    omega
  · rw [← Int.sub_pos, show 1+(j+i-1)^2-(i^2+j^2) = 2*(i-1)*(j-1) by grind]
    exact Int.mul_pos (by omega) (by omega)

def singletons : Nat → State
  | 0 => ⟨1,0,0,0,0⟩
  | n+1 => merge (singletons n) (reduced 1)

def ray (k : Nat) (m : Int) := pairScore (singletons (k-2)) 1 m

theorem affine_ray (k : Nat) (m : Int) :
    ray k m = ray k 1 + (m-1)*(ray k 2-ray k 1) := by
  unfold ray
  generalize singletons (k-2) = p
  simp only [pairScore, D, N, merge, reduced, block]
  grind

theorem ray_signs (m : Int) (hm : 1 ≤ m) :
    0 < ray 3 m ∧ 0 < ray 4 m ∧ 0 < ray 5 m ∧ 0 < ray 6 m ∧
    (0 < ray 7 m ↔ m ≤ 39) ∧ (0 < ray 8 m ↔ m ≤ 9) ∧
    (0 < ray 9 m ↔ m ≤ 3) ∧ (0 < ray 10 m ↔ m = 1) := by
  have a0 := affine_ray 3 m
  have h0 : ray 3 1 = 122786 ∧ ray 3 2 - ray 3 1 = 11571 := by decide +kernel
  rw [h0.2, h0.1] at a0
  have a1 := affine_ray 4 m
  have h1 : ray 4 1 = 3512016 ∧ ray 4 2 - ray 4 1 = 265756 := by decide +kernel
  rw [h1.2, h1.1] at a1
  have a2 := affine_ray 5 m
  have h2 : ray 5 1 = 96190216 ∧ ray 5 2 - ray 5 1 = 5097301 := by decide +kernel
  rw [h2.2, h2.1] at a2
  have a3 := affine_ray 6 m
  have h3 : ray 6 1 = 2502360178 ∧ ray 6 2 - ray 6 1 = 55167918 := by decide +kernel
  rw [h3.2, h3.1] at a3
  have a4 := affine_ray 7 m
  have h4 : ray 7 1 = 60671978742 ∧ ray 7 2 - ray 7 1 = -1579358473 := by decide +kernel
  rw [h4.2, h4.1] at a4
  have a5 := affine_ray 8 m
  have h5 : ray 8 1 = 1310990599484 ∧ ray 8 2 - ray 8 1 = -152274770176 := by decide +kernel
  rw [h5.2, h5.1] at a5
  have a6 := affine_ray 9 m
  have h6 : ray 9 1 = 22010842170284 ∧ ray 9 2 - ray 9 1 = -7917693225831 := by decide +kernel
  rw [h6.2, h6.1] at a6
  have a7 := affine_ray 10 m
  have h7 : ray 10 1 = 87042875855214 ∧ ray 10 2 - ray 10 1 = -343169039291246 := by decide +kernel
  rw [h7.2, h7.1] at a7
  omega

def context (xs : List Int) := run (xs.map reduced)

-- Keep the two lower bounds homogeneous in the product d.
structure Bounds (p : State) (n : Int) : Prop where
  pos : 0 < p.d
  body : 6*n*p.d ≤ 29*p.e
  foot : n*p.d ≤ 29*p.t
  ratio : p.r = 5*p.t
  wedge : p.t ≤ p.w

theorem extend (p : State) (n m : Int) (hn : 0 ≤ n) (hm : 1 ≤ m)
    (h : Bounds p n) : Bounds (merge (reduced m) p) (n+1) := by
  obtain ⟨hd, he, ht, hr, hw⟩ := h
  have ha : 0 < 25+4*m := by omega
  have he' := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt ha)
  have ht' := Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt ha)
  have hw' := Int.mul_le_mul_of_nonneg_left hw (Int.le_of_lt ha)
  have hg := Int.mul_nonneg (show 0 ≤ m-1 by omega) (Int.le_of_lt hd)
  have tn : 0 ≤ p.t := by have := Int.mul_nonneg hn (Int.le_of_lt hd); omega
  have en : 0 ≤ p.e := by
    have := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide) hn) (Int.le_of_lt hd)
    omega
  have me := Int.mul_nonneg (show 0 ≤ m by omega) en
  have mt := Int.mul_nonneg (show 0 ≤ m by omega) tn
  constructor
  · change 0 < (reduced m).d*p.d
    rw [show (reduced m).d = 25+4*m by simp only [reduced, block]; grind]
    exact Int.mul_pos ha hd
  all_goals simp only [merge, reduced, block, hr] <;> grind

theorem context_bounds (xs : List Int) (h : ∀ m ∈ xs, 1 ≤ m) :
    Bounds (context xs) xs.length := by
  induction xs with
  | nil => constructor <;> decide
  | cons m ms ih =>
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    exact extend _ _ _ (by omega) (h m (by simp)) (ih (by grind))

theorem negative_slope (xs : List Int) (h : ∀ m ∈ xs, 1 ≤ m)
    (hlen : 3 ≤ xs.length) : slope (context xs) < 0 := by
  obtain ⟨hd, he, ht, hr, hw⟩ := context_bounds xs h
  have hn := Int.mul_le_mul_of_nonneg_right
    (show (3:Int) ≤ xs.length by omega) (Int.le_of_lt hd)
  rw [Int.mul_assoc] at he
  unfold slope
  omega

theorem concentrate (p : State) (i j : Int) (hi : 1 < i) (hj : 1 < j)
    (hs : slope p < 0) : pairScore p i j < pairScore p 1 (j+i-1) := by
  have e := transfer p i j (1-i)
  rw [show i+(1-i) = 1 by omega, show j-(1-i) = j+i-1 by omega,
    show j-i-(1-i) = j-1 by omega] at e
  rw [← Int.sub_pos, e]
  exact Int.mul_pos_of_neg_of_neg (Int.mul_neg_of_neg_of_pos (by omega) (by omega)) hs

theorem four_slope (x y : Int) :
    slope (context [1+x,1+y]) = 6496-3264*(x+y)-1024*x*y := by
  simp only [context, run, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    slope, merge, reduced, block]
  grind

theorem four_sign (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (slope (context [1+x,1+y]) < 0 ↔ 2 ≤ x+y) ∧
    (0 < slope (context [1+x,1+y]) ↔ x+y ≤ 1) := by
  rw [four_slope, Int.mul_assoc]
  have := Int.mul_nonneg hx hy
  by_cases h : 2 ≤ x+y
  · omega
  have hz : x*y = 0 := by
    rcases show x = 0 ∨ y = 0 by omega with e | e <;> simp [e]
  omega

theorem four_value (x y : Int) :
    pairScore (context [1,1]) (1+x) (1+y) =
      3512016+265756*(x+y)+6496*x*y := by
  have h : context [1,1] = State.mk 841 348 290 58 116 := by rfl
  rw [h]
  simp only [pairScore, D, N, merge, reduced, block]
  grind

theorem four_exception : pairScore (context [1,2]) 2 2 = 4325508 := by
  decide +kernel

-- Removing a leg at fixed order restores a factor of 25.
theorem three_over_four (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pairScore (context [1,1]) (1+x) (1+y) < 25 * score 2 (2+x) (1+y) := by
  have h : 25 * score 2 (2+x) (1+y) - pairScore (context [1,1]) (1+x) (1+y) =
      157584+44919*x+66719*y+15304*(x*y) := by
    rw [four_value, expansion]
    grind
  rw [← Int.sub_pos, h]
  have := Int.mul_nonneg hx hy
  omega

theorem three_over_exception :
    pairScore (context [1,2]) 2 2 < 25 * score 2 3 3 := by decide +kernel

def margin (k : Nat) (m : Int) := 25 * ray k (m+2) - ray (k+1) m

set_option maxHeartbeats 4000000 in
theorem margin_data : ∀ i : Fin 6,
    0 < margin (4+i.val) 1 ∧ margin (4+i.val) 1 < margin (4+i.val) 2 := by
  decide +kernel

theorem fewer_legs (k : Nat) (m : Int) (hk : 4 ≤ k) (hu : k ≤ 9) (hm : 1 ≤ m) :
    ray (k+1) m < 25 * ray k (m+2) := by
  have h := margin_data ⟨k-4, by omega⟩
  simp only [show 4+(k-4) = k by omega] at h
  have e : margin k m = margin k 1 + (m-1)*(margin k 2-margin k 1) := by
    unfold margin
    rw [affine_ray k (m+2), affine_ray (k+1) m, affine_ray k (1+2),
      affine_ray k (2+2)]
    grind
  have hp := Int.mul_nonneg (show 0 ≤ m-1 by omega)
    (show 0 ≤ margin k 2-margin k 1 by omega)
  rw [← Int.sub_pos]
  change 0 < margin k m
  omega

-- Every unbalanced sorted triple is dominated by one of spread two.
theorem spread_two (a b c : Int) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (gap : a+2 ≤ c) :
    ∃ x y : Int, 1 ≤ x ∧ x ≤ y ∧ y ≤ x+2 ∧ x+y+(x+2) = a+b+c ∧
      score a b c ≤ score x y (x+2) ∧
      (score a b c = score x y (x+2) → a = x ∧ b = y ∧ c = x+2) := by
  by_cases h : c = a+2
  · subst c
    exact ⟨a,b,ha,hab,hbc,rfl,Int.le_refl _,fun _ => ⟨rfl,rfl,rfl⟩⟩
  have step : ∃ i j k : Int, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ i+2 ≤ k ∧
      k-i < c-a ∧ i+j+k = a+b+c ∧ score a b c < score i j k := by
    have e := balance a c b gap (by omega)
    by_cases l : a = b
    · refine ⟨b,a+1,c-1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
      simp only [expansion] at e ⊢
      grind
    by_cases r : b = c
    · refine ⟨a+1,c-1,b,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
      simp only [expansion] at e ⊢
      grind
    by_cases wide : a+4 ≤ c
    · refine ⟨a+1,b,c-1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
      simp only [expansion] at e ⊢
      grind
    by_cases m : a+2 ≤ b
    · exact ⟨a+1,b-1,c,by omega,by omega,by omega,by omega,by omega,by omega,
        balance a b c m (by omega)⟩
    have f := balance b c a (by omega) ha
    refine ⟨a,b+1,c-1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    simp only [expansion] at f ⊢
    grind
  obtain ⟨i,j,k,hi,hij,hjk,hg,_,hs,ht⟩ := step
  obtain ⟨x,y,hx,hy,hz,hn,hu,_⟩ := spread_two i j k hi hij hjk hg
  exact ⟨x,y,hx,hy,hz,by omega,by omega,by omega⟩
termination_by (c-a).toNat
decreasing_by omega

-- The sum determines the middle entry and hence the exact loss.
theorem second_gap (x y : Int) (hx : 1 ≤ x) (hl : x ≤ y) (hu : y ≤ x+2) :
    score (x+1) (x+1) y - score x y (x+2) = 840+16*y ∧
    0 < score x y (x+2) := by
  constructor
  · simp only [expansion]
    grind
  rw [expansion]
  have hy : 0 ≤ y := by omega
  have hp : 0 ≤ x := by omega
  have ht : 0 ≤ x+2 := by omega
  have := Int.mul_nonneg hp hy
  have := Int.mul_nonneg hp ht
  have := Int.mul_nonneg hy ht
  have := Int.mul_nonneg (Int.mul_nonneg hp hy) ht
  rw [Int.mul_assoc 16, Int.mul_assoc 16]
  omega

theorem second_over_exception :
    pairScore (context [1,2]) 2 2 < 25 * score 1 3 4 := by decide +kernel

theorem runner_up (a b c x y : Int) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (gap : a+2 ≤ c) (hl : x ≤ y) (hu : y ≤ x+2) (hs : a+b+c = x+y+(x+2)) :
    score a b c + (840+16*y) ≤ score (x+1) (x+1) y ∧
    (score a b c + (840+16*y) = score (x+1) (x+1) y ↔
      a = x ∧ b = y ∧ c = x+2) := by
  obtain ⟨u,v,hp,hq,hr,hn,he,heq⟩ := spread_two a b c ha hab hbc gap
  have eu : u = x := by omega
  have ev : v = y := by omega
  subst u v
  have e := (second_gap x y hp hl hu).1
  refine ⟨by omega, fun h => heq (by omega), ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  omega

-- Keep a singleton to ensure the witness misses the balanced maximum.
theorem unbalanced_over_four (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pairScore (context [1,1]) (1+x) (1+y) < 25 * score 1 (2+x) (2+y) := by
  have e : 25 * score 1 (2+x) (2+y) - pairScore (context [1,1]) (1+x) (1+y) =
      157584+44919*(x+y)+14904*(x*y) := by
    rw [four_value, expansion]
    grind
  rw [← Int.sub_pos, e]
  have := Int.mul_nonneg hx hy
  omega

theorem second_at_eight :
    pairScore (context [1,1]) 1 1 < 25 * score 1 1 3 := by decide +kernel

def signed (xs : List Int) := 4*D (context xs) - N (context xs)

theorem pair_front (i j : Int) (xs : List Int) :
    signed (i::j::xs) = pairScore (context xs) i j := by
  have e : context (i::j::xs) = merge (context xs) (merge (reduced i) (reduced j)) := by
    rw [merge_comm (context xs), merge_assoc]
    rfl
  unfold signed pairScore
  rw [e]

-- n already processed feet are singletons. j carries their surplus.
def loss (n : Nat) (j : Int) : List Int → Int
  | [] => 0
  | i::xs => (i-1)*(j-1)*(-slope (context (xs ++ List.replicate n 1))) +
      loss (n+1) (j+i-1) xs

def surplus (xs : List Int) := xs.sum - (xs.length : Int)

theorem telescope (xs : List Int) (n : Nat) (j : Int) :
    signed (j :: (xs ++ List.replicate n 1)) + loss n j xs =
      signed ((j + surplus xs) :: List.replicate (n + xs.length) 1) := by
  induction xs generalizing n j with
  | nil => simp [loss, surplus]
  | cons i xs ih =>
    let ys := xs ++ List.replicate n (1:Int)
    have step := transfer (context ys) j i (i-1)
    rw [show j+(i-1) = j+i-1 by omega, show i-(i-1) = 1 by omega,
      show i-j-(i-1) = -(j-1) by omega] at step
    have perm : signed ((j+i-1)::1::ys) =
        signed ((j+i-1)::(xs ++ List.replicate (n+1) 1)) := by
      have p : (1::ys).Perm (xs ++ List.replicate (n+1) 1) := by
        rw [List.replicate_succ]
        exact List.perm_middle.symm
      unfold signed context
      rw [reorder ((p.cons (j+i-1)).map reduced)]
    have recStep := ih (n+1) (j+i-1)
    rw [← perm, pair_front] at recStep
    rw [List.cons_append, pair_front, loss, List.length_cons,
      show n + (xs.length+1) = n+1+xs.length by omega,
      show j + surplus (i::xs) = j+i-1 + surplus xs by
        simp [surplus]; omega]
    change pairScore (context ys) j i + ((i-1)*(j-1)*(-slope (context ys)) + _) = _
    grind

def active (xs : List Int) := (xs.filter (fun m => 1 < m)).length

theorem loss_sign (xs : List Int) (n : Nat) (j : Int)
    (h : ∀ m ∈ xs, 1 ≤ m) (hj : 1 ≤ j) (hk : 4 ≤ n + xs.length) :
    0 ≤ loss n j xs ∧ (loss n j xs = 0 ↔ active (j::xs) ≤ 1) := by
  induction xs generalizing n j with
  | nil => simp [loss, active, List.filter_cons]; split <;> simp
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht : ∀ m ∈ xs, 1 ≤ m := by grind
    simp only [List.length_cons] at hk
    obtain ⟨hp, he⟩ := ih (n+1) (j+i-1) ht (by omega) (by omega)
    have hs := negative_slope (xs ++ List.replicate n 1)
      (by simp [List.mem_append, List.mem_replicate]; grind)
      (by simp; omega)
    rw [loss]
    simp only [active, List.filter_cons, decide_eq_true_eq] at he ⊢
    by_cases a : i = 1
    · subst i
      simp at he hp ⊢
      exact ⟨hp, he⟩
    by_cases b : j = 1
    · subst j
      rw [show (1:Int)+i-1 = i by omega] at hp he ⊢
      simp
      exact ⟨hp, he⟩
    have pos := Int.mul_pos (Int.mul_pos (show 0 < i-1 by omega)
      (show 0 < j-1 by omega)) (show 0 < -slope (context (xs ++ List.replicate n 1)) by omega)
    simp [show 1 < i by omega, show 1 < j by omega]
    omega

theorem global_ray (j : Int) (xs : List Int) (hj : 1 ≤ j)
    (h : ∀ m ∈ xs, 1 ≤ m) (hk : 4 ≤ xs.length) :
    signed (j::xs) ≤ ray (xs.length+1) (j+surplus xs) ∧
    (signed (j::xs) = ray (xs.length+1) (j+surplus xs) ↔ active (j::xs) ≤ 1) := by
  have ones (n : Nat) : context (List.replicate n 1) = singletons n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, singletons, ← ih, merge_comm]
      rfl
  have e := telescope xs 0 j
  simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at e
  have eq (m : Int) : signed (m :: List.replicate xs.length 1) = ray (xs.length+1) m := by
    have len : xs.length = (xs.length-1)+1 := by omega
    conv => lhs; arg 1; arg 2; rw [len, List.replicate_succ]
    rw [pair_front, ones, ray, show xs.length+1-2 = xs.length-1 by omega]
    unfold pairScore
    rw [merge_comm (reduced m)]
  rw [eq] at e
  obtain ⟨hp, he⟩ := loss_sign xs 0 j h hj (by omega)
  omega

-- Reserve b while the carrier absorbs all remaining surplus.
theorem reserve (xs : List Int) (n : Nat) (j b : Int)
    (h : ∀ m ∈ xs, 1 ≤ m) (hb : 1 ≤ b) (hj : 2 ≤ j) (hk : 3 ≤ n + xs.length) :
    signed (j::(xs ++ b::List.replicate n 1)) ≤
      signed ((j+surplus xs)::b::List.replicate (n+xs.length) 1) := by
  induction xs generalizing n j with
  | nil => simp [surplus]
  | cons i xs ih =>
    have hi := h i (by simp)
    simp only [List.length_cons] at hk
    let ys := xs ++ b::List.replicate n (1:Int)
    have hs := negative_slope ys
      (by simp [ys, List.mem_append, List.mem_replicate]; grind)
      (by simp [ys]; omega)
    have step := transfer (context ys) j i (i-1)
    rw [show j+(i-1) = j+i-1 by omega, show i-(i-1) = 1 by omega,
      show i-j-(i-1) = -(j-1) by omega] at step
    have gain : 0 ≤ (i-1)*(-(j-1))*slope (context ys) := by
      rw [Int.mul_assoc, Int.neg_mul, ← Int.mul_neg]
      exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have recStep := ih (n+1) (j+i-1) (by grind) (by omega) (by omega)
    have perm : signed ((j+i-1)::1::ys) =
        signed ((j+i-1)::(xs ++ b::List.replicate (n+1) 1)) := by
      have p : (1::ys).Perm (xs ++ b::List.replicate (n+1) 1) := by
        rw [List.replicate_succ]
        have q : (1::((xs ++ [b]) ++ List.replicate n 1)).Perm
            ((xs ++ [b]) ++ 1::List.replicate n 1) := List.perm_middle.symm
        simpa [ys] using q
      unfold signed context
      rw [reorder ((p.cons (j+i-1)).map reduced)]
    rw [← perm, pair_front] at recStep
    rw [List.cons_append, pair_front, List.length_cons,
      show n + (xs.length+1) = n+1+xs.length by omega,
      show j + surplus (i::xs) = j+i-1 + surplus xs by simp [surplus]; omega]
    change pairScore (context ys) j i ≤ _
    omega

-- X is total surplus. The minimum nonzero loss is linear in X-1.
theorem second_fixed (xs : List Int) (j b : Int)
    (h : ∀ m ∈ xs, 1 ≤ m) (hj : 2 ≤ j) (hb : 2 ≤ b) (hk : 3 ≤ xs.length) :
    let X := j + surplus xs + b - 2
    let p := context (List.replicate xs.length 1)
    signed (j::(xs ++ [b])) ≤ pairScore p 2 X ∧
    pairScore p 1 (X+1) - pairScore p 2 X = (X-1)*(-slope p) ∧
    0 < (X-1)*(-slope p) := by
  intro X p
  have hs : slope p < 0 := negative_slope _
    (by simp [List.mem_replicate]) (by simpa using hk)
  have nonneg : 0 ≤ surplus xs := by
    clear hk hs
    induction xs with
    | nil => simp [surplus]
    | cons i xs ih =>
      have hi := h i (by simp)
      have ht := ih (by grind)
      simp [surplus] at ht ⊢
      omega
  let a := j + surplus xs
  have ha : 2 ≤ a := by omega
  have hr := reserve xs 0 j b h (by omega) hj (by omega)
  simp only [List.replicate_zero, Nat.zero_add] at hr
  rw [pair_front] at hr
  have step := transfer p a b (2-a)
  rw [show a+(2-a) = 2 by omega, show b-(2-a) = X by omega,
    show b-a-(2-a) = b-2 by omega] at step
  have gain : 0 ≤ (2-a)*(b-2)*slope p := by
    rw [show 2-a = -(a-2) by omega, Int.neg_mul, Int.neg_mul, ← Int.mul_neg]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have gap := transfer p 2 X (-1)
  rw [show (2:Int)+(-1) = 1 by decide, show X-(-1) = X+1 by omega,
    show X-2-(-1) = X-1 by omega, Int.neg_one_mul, Int.neg_mul, ← Int.mul_neg] at gap
  change signed (j::(xs ++ [b])) ≤ pairScore p a b at hr
  exact ⟨by omega, gap, Int.mul_pos (by omega) (by omega)⟩

-- Freeze an arbitrary tail. Above the floor two, a largest carrier absorbs
-- every excess unit strictly, unless all other movable feet are already two.
theorem fixed_active (xs tail : List Int) (j : Int)
    (h : ∀ i ∈ xs, 2 ≤ i ∧ i ≤ j) (ht : ∀ i ∈ tail, 1 ≤ i)
    (hj : 2 ≤ j) (hk : 4 ≤ xs.length + tail.length) :
    let best := signed ((j + xs.sum - 2 * (xs.length : Int)) ::
      (List.replicate xs.length 2 ++ tail))
    signed (j :: (xs ++ tail)) ≤ best ∧
      (signed (j :: (xs ++ tail)) = best ↔ ∀ i ∈ xs, i = 2) := by
  induction xs generalizing j tail with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi, hij⟩ := h i (by simp)
    simp only [List.length_cons] at hk
    have hs := negative_slope (xs ++ tail) (by
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · have := h m (by simp [hm])
        omega
      · exact ht m hm) (by simp; omega)
    have step := transfer (context (xs ++ tail)) j i (i-2)
    rw [show j+(i-2) = j+i-2 by omega, show i-(i-2) = 2 by omega,
      show i-j-(i-2) = -(j-2) by omega, Int.mul_assoc, Int.neg_mul,
      ← Int.mul_neg] at step
    have recStep := ih (2::tail) (j+i-2) (by
      intro m hm
      have := h m (by simp [hm])
      omega) (by simp; grind) (by omega) (by simp; omega)
    have perm : signed ((j+i-2)::(xs ++ 2::tail)) =
        pairScore (context (xs ++ tail)) (j+i-2) 2 := by
      rw [← pair_front]
      have p : (xs ++ 2::tail).Perm (2::(xs ++ tail)) := List.perm_middle
      unfold signed context
      rw [reorder ((p.cons (j+i-2)).map reduced)]
    dsimp only at recStep ⊢
    have extend : List.replicate xs.length (2:Int) ++ 2::tail =
        List.replicate (xs.length+1) 2 ++ tail := by
      generalize xs.length = n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [List.replicate_succ, List.cons_append] at ih ⊢
        exact congrArg (List.cons 2) ih
    rw [perm, extend] at recStep
    rw [List.cons_append, pair_front, List.sum_cons, List.length_cons,
      show j + (i + xs.sum) - 2 * ((xs.length+1 : Nat) : Int) =
        j+i-2 + xs.sum - 2 * (xs.length : Int) by omega]
    simp only [List.forall_mem_cons]
    by_cases he : i = 2
    · subst i
      simp only [Int.sub_self, Int.zero_mul] at step
      grind
    · have pos := Int.mul_pos (show 0 < i-2 by omega)
        (Int.mul_pos (show 0 < j-2 by omega) (show 0 < -slope (context (xs ++ tail)) by omega))
      exact ⟨by omega, iff_of_false (by omega) (fun e => he e.1)⟩

theorem collapse (xs : List Int) :
    let p := context xs
    let k : Int := xs.length
    5*p.e = k*p.d+p.t ∧ p.r = 5*p.t ∧ p.w = k*p.t := by
  induction xs with
  | nil => decide
  | cons m xs ih =>
    have front : context (m::xs) = merge (reduced m) (context xs) := rfl
    dsimp only at ih
    obtain ⟨he,hr,hw⟩ := ih
    simp only [front, List.length_cons, Int.natCast_add, Int.natCast_one,
      merge, reduced, block]
    constructor
    · grind
    constructor <;> grind

theorem compact_score (xs : List Int) :
    let p := context xs
    let k : Int := xs.length
    5*signed xs = (20+3*k)*p.d + (8-15*k)*p.t := by
  obtain ⟨he,hr,hw⟩ := collapse xs
  simp only [signed, D, N]
  grind

def carrier (xs : List Int) (y : Int) := signed ((2+y)::xs)

theorem carrier_affine (xs : List Int) (y : Int) :
    carrier xs y = carrier xs 0 + y*(carrier xs 1 - carrier xs 0) := by
  have front (m : Int) : context (m::xs) = merge (reduced m) (context xs) := rfl
  simp only [carrier, signed, front, D, N, merge, reduced, block]
  grind

def activeTail (k r : Nat) :=
  List.replicate (r-1) (2:Int) ++ List.replicate (k-r) 1

-- Entries start at r = 1. Negative means unbounded, zero means empty.
def limits : List (Nat × List Int) :=
  [(5, [-1,-1,-1,-1,-1]), (6, [-1,-1,133,37,21,15]),
   (7, [38,19,12,9,8,7,0]), (8, [8,6,5,4,0,0,0,0]),
   (9, [2,2,0,0,0,0,0,0,0]), (10, [0,0,0,0,0,0,0,0,0,0])]

def checkLimit (k r : Nat) (c : Int) : Bool :=
  let xs := activeTail k r
  let a := carrier xs 0
  let b := carrier xs 1 - a
  let t := c - r
  decide ((c < 0 ∧ 0 < a ∧ 0 ≤ b) ∨ (c = 0 ∧ a ≤ 0 ∧ b ≤ 0) ∨
    (0 ≤ t ∧ b < 0 ∧ 0 < a+t*b ∧ a+(t+1)*b ≤ 0))

set_option maxHeartbeats 4000000 in
theorem checked_limits : limits.all (fun (k, row) =>
    row.zipIdx.all (fun (c, i) => checkLimit k (i+1) c)) = true := by
  decide +kernel

theorem active_cutoff (k i : Nat) (row : List Int) (c x : Int)
    (hr : (k,row) ∈ limits) (hc : (c,i) ∈ row.zipIdx) (hx : (i:Int)+1 ≤ x) :
    0 < carrier (activeTail k (i+1)) (x-((i:Int)+1)) ↔ c < 0 ∨ x ≤ c := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked_limits _ hr) _ hc
  change checkLimit k (i+1) c = true at h
  simp only [checkLimit, decide_eq_true_eq, Int.natCast_add, Int.natCast_one] at h
  rw [carrier_affine]
  generalize carrier (activeTail k (i+1)) 0 = a at *
  generalize carrier (activeTail k (i+1)) 1 = d at *
  rcases h with ⟨_,_,hb⟩ | ⟨_,_,hb⟩ | ⟨_,hb,_,_⟩
  · have := Int.mul_nonneg (show 0 ≤ x-(i+1:Int) by omega) hb
    omega
  · have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ x-(i+1:Int) by omega)
    simp only [Int.mul_zero] at this
    omega
  · by_cases he : x ≤ c
    · have := Int.mul_le_mul_of_nonpos_right
        (show x-(i+1:Int) ≤ c-(i+1:Int) by omega) (Int.le_of_lt hb)
      omega
    · have := Int.mul_le_mul_of_nonpos_right
        (show c-(i+1:Int)+1 ≤ x-(i+1:Int) by omega) (Int.le_of_lt hb)
      omega

end Hadamard.Spider.Thick

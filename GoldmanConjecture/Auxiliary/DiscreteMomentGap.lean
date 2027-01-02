import Init

open Std Lean.Grind
namespace Goodman.MomentGap

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Weighted sum of an observable on (node, mass) pairs. -/
def moment (f : R → R) : List (R × R) → R
  | [] => 0
  | (x,w) :: xs => w * f x + moment f xs

/-- A lower bound on the quadratic on the support transfers to the determinant.
Taking the zero function allows any empty open interval (a,b). -/
theorem gap (xs : List (R × R)) (a b : R) (c : R → R)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hs : ∀ z ∈ xs, c z.1 ≤ (z.1-a)*(z.1-b)) :
    let m := moment (fun _ => 1) xs
    let s := moment id xs
    let t := moment (fun x => x*x) xs
    (s-a*m)*(b*m-s) + m*moment c xs ≤ m*t-s*s := by
  have aux : 0 ≤ moment (fun _ => 1) xs ∧
      0 ≤ moment (fun x => x*x) xs - (a+b)*moment id xs +
        a*b*moment (fun _ => 1) xs - moment c xs := by
    induction xs with
    | nil => simp [moment]; grind
    | cons z xs ih =>
      obtain ⟨x,w⟩ := z
      simp only [List.forall_mem_cons] at hw hs
      obtain ⟨hm, hq⟩ := ih hw.2 hs.2
      have h : 0 ≤ w*((x-a)*(x-b)-c x) :=
        OrderedRing.mul_nonneg hw.1 (by have := hs.1; grind)
      simp only [moment, id_eq]
      have := hw.1
      constructor <;> grind
  have := OrderedRing.mul_nonneg aux.1 aux.2
  grind

/-- Adjusting each weight by N-x preserves the determinant in this form. -/
theorem adjusted_gap (xs : List (R × R)) (a b N : R)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hs : ∀ z ∈ xs, z.1 ≤ a ∨ b ≤ z.1) (hab : a ≤ b) :
    let m := moment (fun _ => 1) xs
    let s := moment id xs
    (s-a*m)*(b*m-s) ≤
      s*moment (fun x => N-x) xs - m*moment (fun x => x*(N-x)) xs := by
  have transfer (ys : List (R × R)) :
      moment (fun _ => 0) ys = 0 ∧
      moment (fun x => N-x) ys = N*moment (fun _ => 1) ys - moment id ys ∧
      moment (fun x => x*(N-x)) ys = N*moment id ys - moment (fun x => x*x) ys := by
    induction ys with
    | nil => simp [moment]; grind
    | cons z ys ih =>
      obtain ⟨x,w⟩ := z
      simp only [moment, id_eq]
      grind
  have bound := gap xs a b (fun _ => 0) hw (by
    intro z hz
    rcases hs z hz with h | h
    · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
    · exact OrderedRing.mul_nonneg (by grind) (by grind))
  obtain ⟨h0,h1,h2⟩ := transfer xs
  dsimp only at bound ⊢
  rw [h0] at bound
  rw [h1,h2]
  grind

/-- The residual of the quadratic interpolant to x³ at e,a,b. -/
def residual (e a b x : R) := (x-e)*((x-a)*(x-b))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cubic_identity (xs : List (R × R)) (e a b : R) :
    moment (residual e a b) xs =
      moment (fun x => x*x*x) xs - (e+a+b)*moment (fun x => x*x) xs +
      (e*a+e*b+a*b)*moment id xs - e*a*b*moment (fun _ => 1) xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, id_eq, ih]
    unfold residual
    grind

private theorem quad (x u v : R) (hu : u ≤ v) (hx : x ≤ u ∨ v ≤ x) :
      0 ≤ (x-u)*(x-v) := by
    cases hx
    · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
    · exact OrderedRing.mul_nonneg (by grind) (by grind)
/-- Both facet inequalities, allowing different empty gaps at the two ends. -/
theorem cubic_bounds (xs : List (R × R)) (l h a b c d : R)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧ l ≤ z.1 ∧ z.1 ≤ h ∧
      (z.1 ≤ a ∨ b ≤ z.1) ∧ (z.1 ≤ c ∨ d ≤ z.1)) :
    0 ≤ moment (residual l a b) xs ∧ moment (residual h c d) xs ≤ 0 := by
  induction xs with
  | nil => simp [moment]
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hs
    obtain ⟨hw,hl,hh,ha,hc⟩ := hs.1
    obtain ⟨low,high⟩ := ih hs.2
    have pos := OrderedRing.mul_nonneg hw
      (OrderedRing.mul_nonneg (show 0 ≤ x-l by grind) (quad x a b hab ha))
    have neg := OrderedRing.mul_nonneg hw
      (OrderedRing.mul_nonneg (show 0 ≤ h-x by grind) (quad x c d hcd hc))
    simp only [moment]
    unfold residual at low high ⊢
    constructor <;> grind

/-- The two empty gaps give a lower certificate. Replacing one gap by
the enclosing interval gives an upper certificate. -/
def quartic (a b c d x : R) := ((x-a)*(x-b))*((x-c)*(x-d))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem quartic_identity (xs : List (R × R)) (a b c d : R) :
    moment (quartic a b c d) xs =
      moment (fun x => x*x*x*x) xs - (a+b+c+d)*moment (fun x => x*x*x) xs +
      (a*b+(a+b)*(c+d)+c*d)*moment (fun x => x*x) xs -
      (a*b*(c+d)+(a+b)*c*d)*moment id xs +
      a*b*c*d*moment (fun _ => 1) xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, id_eq, ih]
    unfold quartic
    grind

theorem quartic_bounds (xs : List (R × R)) (l h a b c d u v : R)
    (hab : a ≤ b) (hcd : c ≤ d) (huv : u ≤ v)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧ l ≤ z.1 ∧ z.1 ≤ h ∧
      (z.1 ≤ a ∨ b ≤ z.1) ∧ (z.1 ≤ c ∨ d ≤ z.1) ∧ (z.1 ≤ u ∨ v ≤ z.1)) :
    0 ≤ moment (quartic a b c d) xs ∧ moment (quartic l h u v) xs ≤ 0 := by
  induction xs with
  | nil => simp [moment]
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hs
    obtain ⟨hw,hl,hh,ha,hc,hu⟩ := hs.1
    obtain ⟨low,high⟩ := ih hs.2
    have pos := OrderedRing.mul_nonneg hw
      (OrderedRing.mul_nonneg (quad x a b hab ha) (quad x c d hcd hc))
    have neg := OrderedRing.mul_nonneg hw
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
        (show 0 ≤ x-l by grind) (show 0 ≤ h-x by grind)) (quad x u v huv hu))
    simp only [moment]
    unfold quartic at low high ⊢
    constructor <;> grind

/- Two adjustments introduce the fourth moment with coefficient one. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem twice_adjusted (xs : List (R × R)) (N P : R) :
    moment (fun x => x*x*(N-x)*(P-x)) xs =
      N*P*moment (fun x => x*x) xs - (N+P)*moment (fun x => x*x*x) xs +
      moment (fun x => x*x*x*x) xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, ih]
    grind

/-- Integrate a cubic minorant with a signed error. -/
theorem cubic_minorant (xs : List (R × R)) (f : R → R) (k A B C D : R)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧ A+B*z.1+C*(z.1*z.1)+D*(z.1*z.1*z.1) ≤ k*f z.1) :
    A*moment (fun _ => 1) xs + B*moment id xs +
    C*moment (fun x => x*x) xs + D*moment (fun x => x*x*x) xs ≤ k*moment f xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hs
    have tail := ih hs.2
    have step := OrderedRing.mul_nonneg hs.1.1
      (show 0 ≤ k*f x - (A+B*x+C*(x*x)+D*(x*x*x)) by have := hs.1.2; grind)
    simp only [moment, id_eq]
    grind

/-- Choose sign = 1 for the lower facet and -1 for the upper facet.
The inverse equation is needed only on the finite support. -/
theorem resolvent_bound (xs : List (R × R)) (f : R → R) (H a b c d sign : R)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧ 0 ≤ f z.1 ∧ (H-z.1)*f z.1 = 1 ∧
      0 ≤ sign * quartic a b c d z.1) :
    let E := H - (a+b+c+d)
    let F := H*E + (a*b+(a+b)*(c+d)+c*d)
    let G := H*F - (a*b*(c+d)+(a+b)*c*d)
    sign*G*moment (fun _ => 1) xs + sign*F*moment id xs +
      sign*E*moment (fun x => x*x) xs + sign*moment (fun x => x*x*x) xs ≤
      sign*quartic a b c d H*moment f xs := by
  dsimp only
  apply cubic_minorant
  intro z hz
  obtain ⟨hw,hf,hinv,hq⟩ := hs z hz
  refine ⟨hw, ?_⟩
  have pos := OrderedRing.mul_nonneg hq hf
  let E := H - (a+b+c+d)
  let F := H*E + (a*b+(a+b)*(c+d)+c*d)
  let G := H*F - (a*b*(c+d)+(a+b)*c*d)
  let L := sign*G + sign*F*z.1 + sign*E*(z.1*z.1) + sign*(z.1*z.1*z.1)
  have eq : sign*quartic a b c d H*f z.1 =
      L*((H-z.1)*f z.1) + sign*quartic a b c d z.1*f z.1 := by
    unfold L G F E quartic
    grind
  rw [hinv] at eq
  change L ≤ _
  grind

/-- Integrals in a Newton basis, with an extra power of the node. -/
def tower (f : R → R) (n : Nat) := moment (fun x => f x * x^n)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem tower_step (xs : List (R × R)) (f : R → R) (a : R) (n : Nat) :
    tower f (n+1) xs = tower (fun x => f x * (x-a)) n xs + a * tower f n xs := by
  unfold tower
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, Lean.Grind.Semiring.pow_succ]
    grind

/-- Remove one nonnegative root while preserving comparison at every degree. -/
theorem tower_peel (xs ys : List (R × R)) (f : R → R) (a : R) (ha : 0 ≤ a)
    (base : moment f xs = moment f ys)
    (next : ∀ n, tower (fun x => f x * (x-a)) n xs ≥
      tower (fun x => f x * (x-a)) n ys) :
    ∀ n, tower f n xs ≥ tower f n ys := by
  intro n
  induction n with
  | zero => simp [tower, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one, base]
  | succ n ih =>
    rw [tower_step xs f a, tower_step ys f a]
    have h := next n
    have := OrderedRing.mul_nonneg ha (show 0 ≤ tower f n xs - tower f n ys by grind)
    grind

private theorem tower_sign (xs : List (R × R)) (f : R → R) (n : Nat)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧ 0 ≤ z.1 ∧ 0 ≤ f z.1) :
    0 ≤ tower f n xs := by
  unfold tower
  induction xs with
  | nil => simp [moment]
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hs
    have ht := ih hs.2
    have hx : 0 ≤ x := hs.1.2.1
    have hp : 0 ≤ x^n := by
      clear ht ih
      induction n with
      | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
      | succ n h =>
        rw [Lean.Grind.Semiring.pow_succ]
        exact OrderedRing.mul_nonneg h hx
    have hw := OrderedRing.mul_nonneg hs.1.1 (OrderedRing.mul_nonneg hs.1.2.2 hp)
    simp only [moment]
    grind

/-- Accumulate the nodal polynomial in multiplication order. -/
def nodal (f : R → R) (roots : List R) (x : R) :=
  roots.foldl (fun v a => v * (x-a)) (f x)

/-- Any order of moment matching suffices. Put the larger distribution
first. One support typically consists entirely of roots. -/
theorem all_powers (xs ys : List (R × R)) (roots : List R) (f : R → R)
    (hr : ∀ a ∈ roots, 0 ≤ a)
    (matchMom : ∀ n < roots.length, tower f n xs = tower f n ys)
    (pos : ∀ z ∈ xs, 0 ≤ z.2 ∧ 0 ≤ z.1 ∧ 0 ≤ nodal f roots z.1)
    (neg : ∀ z ∈ ys, 0 ≤ z.2 ∧ 0 ≤ z.1 ∧ 0 ≤ -nodal f roots z.1) :
    ∀ n, tower f n xs ≥ tower f n ys := by
  induction roots generalizing f with
  | nil =>
    intro n
    have hx := tower_sign xs f n pos
    have hy := tower_sign ys (fun x => -f x) n neg
    have eq : ∀ zs : List (R × R), tower (fun x => -f x) n zs = -tower f n zs := by
      intro zs
      unfold tower
      induction zs with
      | nil => simp [moment]; grind
      | cons z zs h =>
        obtain ⟨x,w⟩ := z
        simp only [moment, h]
        grind
    rw [eq] at hy
    grind
  | cons a roots ih =>
    simp only [List.forall_mem_cons] at hr
    simp only [List.length_cons] at matchMom
    apply tower_peel xs ys f a hr.1
    · have h := matchMom 0 (by omega)
      simpa [tower, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one] using h
    apply ih _ hr.2 _ pos neg
    intro n hn
    have h := matchMom (n+1) (by omega)
    rw [tower_step xs f a, tower_step ys f a, matchMom n (by omega)] at h
    grind

/-- Successive adjustments, retaining the original nodes and weights. -/
def tilted (f : R → R) (poles : List R) (x : R) :=
  poles.foldl (fun v N => v * (N-x)) (f x)

def orientation (poles : List R) : R :=
  poles.foldr (fun _ s => -s) 1

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem tilt_step (xs : List (R × R)) (f : R → R) (N : R) (n : Nat) :
    tower (fun x => f x * (N-x)) n xs = N*tower f n xs - tower f (n+1) xs := by
  unfold tower
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, Lean.Grind.Semiring.pow_succ]
    grind

/-- A chain of m adjustments consumes m matching conditions. At the
first unmatched degree only the leading coefficient survives. -/
theorem tilt_difference (xs ys : List (R × R)) (poles : List R) (f : R → R) (n : Nat)
    (agree : ∀ k < poles.length, tower f (n+k) xs = tower f (n+k) ys) :
    tower (tilted f poles) n xs - tower (tilted f poles) n ys =
      orientation poles * (tower f (n+poles.length) xs - tower f (n+poles.length) ys) := by
  induction poles generalizing f with
  | nil => simp [orientation, Lean.Grind.Semiring.one_mul]; rfl
  | cons N ps ih =>
    simp only [List.length_cons] at agree
    let g := fun x => f x * (N-x)
    have h := ih g (by
      intro k hk
      unfold g
      rw [tilt_step, tilt_step, agree k (by omega), Nat.add_assoc,
        agree (k+1) (by omega)])
    change tower (tilted g ps) n xs - tower (tilted g ps) n ys = _
    rw [h]
    unfold g
    rw [tilt_step, tilt_step, agree ps.length (by omega), Nat.add_assoc]
    simp only [orientation, List.foldr_cons, List.length_cons]
    grind

/-- The determinant width is the common adjusted mass times the
first unmatched moment difference, with alternating orientation. -/
theorem determinant_transport (xs ys : List (R × R)) (poles : List R) (f : R → R)
    (agree : ∀ k < poles.length + 2, tower f k xs = tower f k ys) :
    let t := tilted f poles
    tower t 0 xs * tower t 2 xs - tower t 1 xs * tower t 1 xs -
      (tower t 0 ys * tower t 2 ys - tower t 1 ys * tower t 1 ys) =
    tower t 0 xs * (orientation poles *
      (tower f (2+poles.length) xs - tower f (2+poles.length) ys)) := by
  dsimp only
  have diff (n : Nat) (hn : n ≤ 2) :=
    tilt_difference xs ys poles f n (by intro k hk; exact agree _ (by omega))
  have same (n : Nat) (hn : n < 2) :
      tower (tilted f poles) n xs = tower (tilted f poles) n ys := by
    have h := diff n (by omega)
    rw [agree (n+poles.length) (by omega)] at h
    grind
  rw [← same 0 (by decide), ← same 1 (by decide), ← diff 2 (by decide)]
  grind

end

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem inverse_step (xs : List (R × R)) (f g : R → R) (N H : R)
    (inv : ∀ z ∈ xs, (H-z.1)*g z.1 = 1) :
    moment (fun x => f x * (N-x) * g x) xs =
      moment f xs + (N-H)*moment (fun x => f x * g x) xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at inv
    have eq : (N-x)*g x = 1+(N-H)*g x := by have := inv.1; grind
    simp only [moment, ih inv.2]
    rw [Lean.Grind.Semiring.mul_assoc (f x), eq]
    grind

/-- Transport an exterior reciprocal sum across any matched chain.
Taking the poles to be facet roots also certifies the original
reciprocal comparison by the sign of the tilted residual. -/
theorem inverse_transport (xs ys : List (R × R)) (ps : List R) (f g : R → R) (H : R)
    (ix : ∀ z ∈ xs, (H-z.1)*g z.1 = 1)
    (iy : ∀ z ∈ ys, (H-z.1)*g z.1 = 1)
    (agree : ∀ k < ps.length, tower f k xs = tower f k ys) :
    moment (fun x => tilted f ps x * g x) xs -
      moment (fun x => tilted f ps x * g x) ys =
    tilted (fun _ => 1) ps H *
      (moment (fun x => f x * g x) xs - moment (fun x => f x * g x) ys) := by
  induction ps generalizing f with
  | nil => simp [tilted, Lean.Grind.Semiring.one_mul]
  | cons N ps ih =>
    simp only [List.length_cons] at agree
    have base := agree 0 (by omega)
    simp only [tower, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one] at base
    have step := ih (fun x => f x * (N-x)) (by
      intro k hk
      rw [tilt_step, tilt_step, agree k (by omega), agree (k+1) (by omega)])
    have factor : tilted (fun _ => (1 : R)) (N :: ps) H =
        (N-H)*tilted (fun _ => 1) ps H := by
      suffices ∀ (l : List R) (v : R),
          l.foldl (fun u a => u * (a-H)) (v*(N-H)) =
          (N-H)*l.foldl (fun u a => u * (a-H)) v from this ps 1
      intro l
      induction l with
      | nil => intro v; simp; grind
      | cons a l h =>
        intro v
        simp only [List.foldl_cons]
        rw [show v*(N-H)*(a-H) = v*(a-H)*(N-H) by grind, h]
    rw [inverse_step xs f g N H ix, inverse_step ys f g N H iy, base] at step
    rw [factor]
    simp only [tilted, List.foldl_cons] at step ⊢
    grind

/-- Recover ordinary moments from reciprocal weights on the support. -/
theorem lift_step (xs : List (R × R)) (g : R → R) (H : R) (n : Nat)
    (inv : ∀ z ∈ xs, (H-z.1)*g z.1 = 1) :
    tower (fun _ => 1) n xs = H*tower g n xs - tower g (n+1) xs := by
  rw [← tilt_step]
  unfold tower
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at inv
    have h : g x * (H-x) = 1 := by have := inv.1; grind
    simp only [moment, ih inv.2, h]

/-- One reciprocal constraint gives an extra matching lifted moment. -/
theorem lift_matching (xs ys : List (R × R)) (g : R → R) (H : R) (d : Nat)
    (ix : ∀ z ∈ xs, (H-z.1)*g z.1 = 1)
    (iy : ∀ z ∈ ys, (H-z.1)*g z.1 = 1) :
    (tower g 0 xs = tower g 0 ys ∧
      ∀ k < d, tower (fun _ => 1) k xs = tower (fun _ => 1) k ys) ↔
    ∀ k < d+1, tower g k xs = tower g k ys := by
  constructor
  · rintro ⟨base, agree⟩ k hk
    induction k with
    | zero => exact base
    | succ k ih =>
      have h := agree k (by omega)
      rw [lift_step xs g H k ix, lift_step ys g H k iy, ih (by omega)] at h
      grind
  · intro agree
    refine ⟨agree 0 (by omega), ?_⟩
    intro k hk
    rw [lift_step xs g H k ix, lift_step ys g H k iy,
      agree k (by omega), agree (k+1) (by omega)]

/-- On a fixed reciprocal slice the next lifted moment enters the
adjusted determinant with reversed orientation. -/
theorem determinant_slice (xs ys : List (R × R)) (ps : List R) (g : R → R) (H : R)
    (ix : ∀ z ∈ xs, (H-z.1)*g z.1 = 1)
    (iy : ∀ z ∈ ys, (H-z.1)*g z.1 = 1)
    (base : tower g 0 xs = tower g 0 ys)
    (agree : ∀ k < ps.length + 2, tower (fun _ => 1) k xs = tower (fun _ => 1) k ys) :
    let t := tilted (fun _ => (1 : R)) ps
    let d := 2 + ps.length
    tower t 0 xs * tower t 2 xs - tower t 1 xs * tower t 1 xs -
      (tower t 0 ys * tower t 2 ys - tower t 1 ys * tower t 1 ys) =
    tower t 0 xs * (orientation ps * (tower g (d+1) ys - tower g (d+1) xs)) := by
  dsimp only
  have same := (lift_matching xs ys g H (ps.length+2) ix iy).mp
    ⟨base, agree⟩ (2+ps.length) (by omega)
  rw [determinant_transport xs ys ps (fun _ => 1) agree,
    lift_step xs g H (2+ps.length) ix, lift_step ys g H (2+ps.length) iy, same]
  grind


/-- Starting with the fully lifted density, remove denominator factors in
reverse order. Record the mass before each removal. -/
def prefixMasses (xs ys : List (R × R)) (f : R → R) : List R → Prop
  | [] => True
  | H :: ps => tower f 0 xs = tower f 0 ys ∧
      prefixMasses xs ys (fun x => f x * (H-x)) ps

/-- Each prescribed mass buys exactly one more lifted moment. No
distinctness of the poles or division in the coefficient ring is needed. -/
theorem prefix_matching (xs ys : List (R × R)) (ps : List R) (f : R → R) (d : Nat) :
    (prefixMasses xs ys f ps ∧
      ∀ k < d, tower (tilted f ps) k xs = tower (tilted f ps) k ys) ↔
    ∀ k < d + ps.length, tower f k xs = tower f k ys := by
  induction ps generalizing f with
  | nil => simp [prefixMasses, tilted, tower]
  | cons H ps ih =>
    let g := fun x => f x * (H-x)
    rw [prefixMasses, and_assoc, List.length_cons]
    change (_ ∧ prefixMasses xs ys g ps ∧
      ∀ k < d, tower (tilted g ps) k xs = tower (tilted g ps) k ys) ↔ _
    rw [ih g]
    constructor
    · rintro ⟨base, agree⟩ k hk
      induction k with
      | zero => exact base
      | succ k step =>
        have h := agree k (by omega)
        unfold g at h
        rw [tilt_step, tilt_step, step (by omega)] at h
        grind
    · intro agree
      refine ⟨agree 0 (by omega), ?_⟩
      intro k hk
      unfold g
      rw [tilt_step, tilt_step, agree k (by omega), agree (k+1) (by omega)]

/-- Transport the first free ordinary power through all the constraints. -/
theorem prefix_difference (xs ys : List (R × R)) (ps : List R) (f : R → R) (d : Nat)
    (masses : prefixMasses xs ys f ps)
    (agree : ∀ k < d, tower (tilted f ps) k xs = tower (tilted f ps) k ys) :
    tower (tilted f ps) d xs - tower (tilted f ps) d ys =
      orientation ps * (tower f (d+ps.length) xs - tower f (d+ps.length) ys) := by
  apply tilt_difference
  intro k hk
  exact (prefix_matching xs ys ps f d).mp ⟨masses, agree⟩ (d+k) (by omega)

/-- Cross-multiplied interpolation error for a fresh reciprocal query.
The poles describe prescribed prefix masses. The roots describe a facet.
The query numerator qs can omit matching factors for higher inverse powers.
Keeping the factors on both sides also handles a query at a known pole. -/
theorem prefix_resolvent_error (xs ys : List (R × R)) (ps qs roots : List R)
    (f g : R → R) (d : Nat) (H : R)
    (ix : ∀ z ∈ xs, (H-z.1)*g z.1 = 1)
    (iy : ∀ z ∈ ys, (H-z.1)*g z.1 = 1)
    (masses : prefixMasses xs ys f ps)
    (agree : ∀ k < d, tower (tilted f ps) k xs = tower (tilted f ps) k ys)
    (degree : qs.length <= d + ps.length)
    (size : roots.length = d + ps.length)
    (vanish : ∀ z ∈ ys, tilted f roots z.1 = 0) :
    tilted (fun _ => 1) roots H *
      (moment (fun x => tilted f qs x * g x) xs -
       moment (fun x => tilted f qs x * g x) ys) =
    tilted (fun _ => 1) qs H * moment (fun x => tilted f roots x * g x) xs := by
  have matched := (prefix_matching xs ys ps f d).mp ⟨masses, agree⟩
  have zero : moment (fun x => tilted f roots x * g x) ys = 0 := by
    clear matched masses agree iy
    induction ys with
    | nil => rfl
    | cons z zs ih =>
      obtain ⟨x,w⟩ := z
      have h : tilted f roots x = 0 := vanish (x,w) (by simp)
      rw [moment, h, ih (fun z hz => vanish z (by simp [hz]))]
      grind
  have residualEq := inverse_transport xs ys roots f g H ix iy
    (fun k hk => matched k (by omega))
  rw [zero] at residualEq
  rw [inverse_transport xs ys qs f g H ix iy (fun k hk => matched k (by omega))]
  grind

/-- A fresh reciprocal measurement is equivalent to one extra lifted
moment. The unit hypothesis also works over rings with zero divisors. -/
theorem condition_inverse (xs ys : List (R × R)) (qs : List R)
    (f g : R → R) (H u : R) (n : Nat)
    (ix : ∀ z ∈ xs, (H-z.1)*g z.1 = 1)
    (iy : ∀ z ∈ ys, (H-z.1)*g z.1 = 1)
    (unit : u * tilted (fun _ => 1) qs H = 1)
    (degree : qs.length ≤ n)
    (agree : ∀ k < n, tower f k xs = tower f k ys) :
    (moment (fun x => tilted f qs x * g x) xs =
      moment (fun x => tilted f qs x * g x) ys) ↔
    ∀ k < n+1, tower (fun x => f x * g x) k xs =
      tower (fun x => f x * g x) k ys := by
  have transport := inverse_transport xs ys qs f g H ix iy
    (fun k hk => agree k (by omega))
  have cancel (zs : List (R × R)) (inv : ∀ z ∈ zs, (H-z.1)*g z.1 = 1) (k : Nat) :
      tower (tilted (fun x => f x * g x) [H]) k zs = tower f k zs := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      obtain ⟨x,w⟩ := z
      have h : (H-x)*g x = 1 := inv (x,w) (by simp)
      have eq : f x * g x * (H-x) = f x := by grind
      specialize ih (fun z hz => inv z (by simp [hz]))
      simp only [tower, tilted, List.foldl, moment, eq] at ih ⊢
      rw [ih]
  rw [← show [H].length = 1 from rfl, ← prefix_matching xs ys [H] _ n]
  have old : ∀ k < n, tower (tilted (fun x => f x * g x) [H]) k xs =
      tower (tilted (fun x => f x * g x) [H]) k ys := by
    intro k hk
    rw [cancel xs ix, cancel ys iy, agree k hk]
  rw [and_iff_left old, prefixMasses, prefixMasses, and_true]
  have base : (fun x : R => f x * g x * x^0) = (fun x => f x * g x) := by
    funext x
    grind
  unfold tower
  rw [base]
  constructor
  · intro h
    have scaled := congrArg (fun a : R => u * a) transport
    grind
  · intro h
    grind

end
end Goodman.MomentGap

namespace Goodman.MomentGap

variable {R : Type} [CommRing R]

/-- Evaluate the functional on a product of linear factors using one
forward elimination per root. Only entries 0 through roots.length matter. -/
def rootValue (m : Nat → R) : List R → R
  | [] => m 0
  | a :: rest => rootValue (fun k => a * m k - m (k+1)) rest

theorem rootValue_eq (xs : List (R × R)) (f : R → R) (m : Nat → R)
    (roots : List R)
    (agree : ∀ k ≤ roots.length, m k = tower f k xs) :
    rootValue m roots = moment (tilted f roots) xs := by
  induction roots generalizing m f with
  | nil =>
    rw [rootValue, agree 0 (by omega)]
    have h : (fun x : R => f x * x^0) = f := by funext x; grind
    unfold tower
    rw [h]
    rfl
  | cons a rest ih =>
    rw [rootValue]
    apply ih (fun x => f x * (a-x))
    intro k hk
    simp only [List.length_cons] at agree
    rw [tilt_step, agree k (by omega), agree (k+1) (by omega)]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A negative signed value excludes any representation on nodes
where the signed polynomial (including any density f) is nonnegative. -/
theorem root_separator (xs : List (R × R)) (f : R → R) (m : Nat → R)
    (roots : List R) (s : R)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hs : ∀ z ∈ xs, 0 ≤ s * tilted f roots z.1)
    (bad : s * rootValue m roots < 0) :
    ¬ (∀ k ≤ roots.length, m k = tower f k xs) := by
  intro agree
  rw [rootValue_eq xs f m roots agree] at bad
  suffices 0 ≤ s * moment (tilted f roots) xs by grind
  clear agree bad
  induction xs with
  | nil => simp [moment]; grind
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hw hs
    have h := ih hw.2 hs.2
    have h' : 0 ≤ w * (s * tilted f roots x) := OrderedRing.mul_nonneg hw.1 hs.1
    rw [moment]
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap

variable {R : Type} [CommRing R]

/-- Once lower moments agree, only the leading coefficient survives. -/
theorem rootValue_difference (m n : Nat → R) (roots : List R)
    (agree : ∀ k < roots.length, m k = n k) :
    rootValue m roots - rootValue n roots =
      (-1 : R)^roots.length * (m roots.length - n roots.length) := by
  induction roots generalizing m n with
  | nil => simp [rootValue, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul]
  | cons a rest ih =>
    simp only [rootValue, List.length_cons] at *
    rw [ih _ _ (by
      intro k hk
      rw [agree k (by omega), agree (k+1) (by omega)]),
      agree rest.length (by omega), Lean.Grind.Semiring.pow_succ]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A prefix witness annihilating the proposed product both computes its
signed residual and rules out every shorter separator on the same grid.
For minimality it suffices to test competing signs on the witness support. -/
theorem minimum_root_separator (xs : List (R × R)) (f : R → R) (m : Nat → R)
    (roots : List R) (s : R)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (agree : ∀ k < roots.length, m k = tower f k xs)
    (vanish : moment (tilted f roots) xs = 0)
    (bad : s * ((-1 : R)^roots.length *
      (m roots.length - tower f roots.length xs)) < 0) :
    s * rootValue m roots < 0 ∧
    ∀ (other : List R) (t : R), other.length < roots.length →
      (∀ z ∈ xs, 0 ≤ t * tilted f other z.1) →
      0 ≤ t * rootValue m other := by
  constructor
  · have h := rootValue_difference m (fun k => tower f k xs) roots agree
    rw [rootValue_eq xs f (fun k => tower f k xs) roots (by intros; rfl), vanish] at h
    grind
  · intro other t shorter hs
    by_cases neg : t * rootValue m other < 0
    case neg => grind
    exfalso
    exact root_separator xs f m other t hw hs neg (fun k hk => agree k (by omega))

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {R : Type} [CommRing R]

private theorem tilted_zero (rs : List R) (x : R) (f : R → R)
    (h : f x = 0 ∨ x ∈ rs) : tilted f rs x = 0 := by
  induction rs generalizing f with
  | nil => simpa [tilted] using h
  | cons a rs ih =>
    apply ih (fun y => f y * (a-y))
    simp only [List.mem_cons] at h
    grind

/-- The grid polynomial annihilates every shifted moment window. -/
theorem grid_recurrence (xs : List (R × R)) (rs : List R) (f : R → R)
    (cover : ∀ z ∈ xs, z.1 ∈ rs) (n : Nat) :
    rootValue (fun k => tower f (n+k) xs) rs = 0 := by
  let g := fun x => f x * x^n
  rw [rootValue_eq xs g _ rs (by
    intro k _
    unfold tower g
    simp only [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.mul_assoc])]
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at cover
    rw [moment, tilted_zero rs x g (.inr cover.1), ih cover.2]
    grind

private theorem sign_cancel (n : Nat) (a : R) (h : (-1 : R)^n * a = 0) : a = 0 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul] at h; exact h
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ] at h
    apply ih
    grind

/-- A finite list of observations extends a known prefix witness exactly
when every complete shifted window satisfies the grid recurrence. -/
theorem grid_extension (xs : List (R × R)) (rs : List R) (f : R → R)
    (cover : ∀ z ∈ xs, z.1 ∈ rs) (m : Nat → R) (len : Nat)
    (prefix_eq : ∀ k < rs.length, m k = tower f k xs) :
    (∀ k < len, m k = tower f k xs) ↔
    ∀ n, n + rs.length < len → rootValue (fun k => m (n+k)) rs = 0 := by
  constructor
  · intro agree n hn
    have h := rootValue_difference (fun k => m (n+k))
      (fun k => tower f (n+k) xs) rs (fun k hk => agree _ (by omega))
    rw [grid_recurrence xs rs f cover n, agree _ hn] at h
    grind
  · intro rec_eq d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      by_cases small : d < rs.length
      · exact prefix_eq d small
      let n := d - rs.length
      have e : n + rs.length = d := by omega
      have h := rootValue_difference (fun k => m (n+k))
        (fun k => tower f (n+k) xs) rs (fun k hk => ih _ (by omega) (by omega))
      rw [rec_eq n (by omega), grid_recurrence xs rs f cover n, e] at h
      have := sign_cancel rs.length (m d - tower f d xs) (by grind)
      grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K]

/-- Invert a square moment system by removing the first node at each step. -/
def recover : List K → (Nat → K) → List (K × K)
  | [], _ => []
  | a :: rs, m =>
    let tail := (recover rs (fun k => m (k+1) - a*m k)).map
      (fun z => (z.1, z.2 * (z.1-a)⁻¹))
    (a, m 0 - tower (fun _ => 1) 0 tail) :: tail

theorem recover_nodes (rs : List K) (m : Nat → K) :
    (recover rs m).map Prod.fst = rs := by
  induction rs generalizing m with
  | nil => rfl
  | cons a rs ih => simp [recover, List.map_map, Function.comp_def, ih]

private theorem undo_shift (xs : List (K × K)) (a : K)
    (ha : a ∉ xs.map Prod.fst) (n : Nat) :
    tower (fun x => 1 * (x-a)) n
      (xs.map (fun z => (z.1, z.2 * (z.1-a)⁻¹))) = tower (fun _ => 1) n xs := by
  unfold tower
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.map_cons, List.mem_cons, _root_.not_or] at ha
    have h := Field.inv_mul_cancel (show x-a ≠ 0 by grind)
    simp only [List.map_cons, moment, ih ha.2]
    grind

theorem recover_prefix (rs : List K) (m : Nat → K) (hd : rs.Nodup) :
    ∀ k < rs.length, m k = tower (fun _ => 1) k (recover rs m) := by
  induction rs generalizing m with
  | nil => simp
  | cons a rs ih =>
    rw [List.nodup_cons] at hd
    let b := fun k => m (k+1) - a*m k
    have ha : a ∉ (recover rs b).map Prod.fst := by rw [recover_nodes]; exact hd.1
    intro k
    induction k with
    | zero =>
      intro _
      rw [recover]
      unfold tower
      simp only [moment, Semiring.pow_zero]
      grind
    | succ k hk =>
      intro bound
      rw [tower_step _ _ a, ← hk (by omega)]
      have e := ih b hd.2 k (by simp at bound; omega)
      rw [recover]
      have u := undo_shift (recover rs b) a ha k
      unfold tower at *
      simp only [moment]
      unfold b at *
      grind

/-- For distinct nodes the window test alone characterizes signed realizability. -/
theorem signed_grid_test (rs : List K) (hd : rs.Nodup) (m : Nat → K) (len : Nat) :
    (∃ xs : List (K × K), xs.map Prod.fst = rs ∧
      ∀ k < len, m k = tower (fun _ => 1) k xs) ↔
    ∀ n, n + rs.length < len → rootValue (fun k => m (n+k)) rs = 0 := by
  constructor
  · rintro ⟨xs, rfl, h⟩ n hn
    have e := rootValue_difference (fun k => m (n+k))
      (fun k => tower (fun _ => 1) (n+k) xs) (xs.map Prod.fst)
      (fun k hk => h _ (by omega))
    rw [grid_recurrence xs _ _ (fun z hz => List.mem_map_of_mem hz) n, h _ hn] at e
    grind
  · intro windows
    refine ⟨recover rs m, recover_nodes rs m, ?_⟩
    apply (grid_extension _ rs _ _ m len (recover_prefix rs m hd)).mpr windows
    intro z hz
    exact recover_nodes rs m ▸ List.mem_map_of_mem (f := Prod.fst) hz

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K]

private theorem scaled_tail (xs : List (K × K)) (a : K) (n : Nat) :
    tower (fun _ => 1) n (xs.map (fun z => (z.1, z.2 * (z.1-a)))) =
      tower (fun x => 1 * (x-a)) n xs := by
  unfold tower
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.map_cons, moment, ih]
    grind

/-- Recovery is a left inverse even for signed masses and arbitrary nodes. -/
theorem recover_unique (xs : List (K × K)) (m : Nat → K)
    (hd : (xs.map Prod.fst).Nodup)
    (match_m : ∀ k < xs.length, m k = tower (fun _ => 1) k xs) :
    recover (xs.map Prod.fst) m = xs := by
  generalize hl : xs.length = n
  induction n generalizing xs m with
  | zero => simp at hl; subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons z xs =>
      obtain ⟨a,w⟩ := z
      simp only [List.map_cons, List.nodup_cons] at hd
      let ys := xs.map (fun z => (z.1, z.2 * (z.1-a)))
      have nodes : ys.map Prod.fst = xs.map Prod.fst := by
        simp [ys, List.map_map, Function.comp_def]
      have len : ys.length = n := by simp [ys]; simpa using hl
      let b := fun k => m (k+1) - a*m k
      have tail := ih ys b (nodes.symm ▸ hd.2) (by
        intro k hk
        unfold b
        rw [match_m _ (by simp at hl ⊢; omega), match_m _ (by simp at hl ⊢; omega),
          tower_step _ _ a, scaled_tail]
        unfold tower
        simp only [moment]
        grind) len
      rw [nodes] at tail
      have undo : ys.map (fun z => (z.1, z.2 * (z.1-a)⁻¹)) = xs := by
        unfold ys
        rw [List.map_map]
        conv => rhs; rw [← List.map_id xs]
        apply List.map_congr_left
        intro z hz
        obtain ⟨x,v⟩ := z
        have ne : x ≠ a := by
          intro e
          subst x
          exact hd.1 (List.mem_map_of_mem (f := Prod.fst) hz)
        have cancel := Field.inv_mul_cancel (show x-a ≠ 0 by grind)
        simp only [Function.comp_apply, id_eq, Prod.mk.injEq]
        grind
      have mass := match_m 0 (by simp)
      rw [List.map_cons, recover]
      dsimp only [b] at tail
      dsimp only
      rw [tail, undo]
      unfold tower at *
      simp only [moment, Semiring.pow_zero] at mass
      grind

/-- Any predicate on the weights can be checked on the one recovered list. -/
theorem constrained_grid_test (rs : List K) (hd : rs.Nodup) (m : Nat → K)
    (len : Nat) (full : rs.length ≤ len) (P : List (K × K) → Prop) :
    (∃ xs : List (K × K), xs.map Prod.fst = rs ∧ P xs ∧
      ∀ k < len, m k = tower (fun _ => 1) k xs) ↔
    P (recover rs m) ∧
      ∀ n, n + rs.length < len → rootValue (fun k => m (n+k)) rs = 0 := by
  constructor
  · rintro ⟨xs, rfl, hp, h⟩
    simp only [List.length_map] at full
    rw [recover_unique xs m hd (fun k hk => h k (by omega))]
    exact ⟨hp, (signed_grid_test _ hd m len).mp ⟨xs, rfl, h⟩⟩
  · rintro ⟨hp, hw⟩
    obtain ⟨xs, rfl, h⟩ := (signed_grid_test rs hd m len).mpr hw
    simp only [List.length_map] at full
    rw [recover_unique xs m hd (fun k hk => h k (by omega))] at hp
    exact ⟨xs, rfl, hp, h⟩

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K]

/-- Combine two mass vectors in the same node order. -/
def mixMass (t : K) (xs ys : List (K × K)) :=
  List.zipWith (fun x y => (x.1, (1-t)*x.2 + t*y.2)) xs ys

theorem mixMass_spec (t : K) (xs ys : List (K × K))
    (same : xs.map Prod.fst = ys.map Prod.fst) (f : K → K) :
    (mixMass t xs ys).map Prod.fst = xs.map Prod.fst ∧
    moment f (mixMass t xs ys) = (1-t)*moment f xs + t*moment f ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [mixMass, moment] at * <;> grind
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨nodes, mass⟩ := ih ys same.2
      unfold mixMass at *
      simp only [List.zipWith, List.map_cons, nodes, moment, mass, same.1]
      grind

/-- With any one observation omitted, the entire signed solution set is
parametrized by the missing value, using just two inversions. -/
theorem missing_moment_test (rs : List K) (hd : rs.Nodup) (m : Nat → K)
    (j : Nat) (hj : j < rs.length) (P : List (K × K) → Prop) :
    (∃ xs : List (K × K), xs.map Prod.fst = rs ∧ P xs ∧
      ∀ k < rs.length, k ≠ j → m k = tower (fun _ => 1) k xs) ↔
    ∃ t : K, P (mixMass t (recover rs (fun k => if k = j then 0 else m k))
      (recover rs (fun k => if k = j then 1 else m k))) := by
  let fill := fun (t : K) (k : Nat) => if k = j then t else m k
  let line := fun t => mixMass t (recover rs (fill 0)) (recover rs (fill 1))
  have spec (t : K) (k : Nat) (hk : k < rs.length) :
      (line t).map Prod.fst = rs ∧ fill t k = tower (fun _ => 1) k (line t) := by
    obtain ⟨nodes, mass⟩ := mixMass_spec t (recover rs (fill 0)) (recover rs (fill 1))
      (by rw [recover_nodes, recover_nodes]) (fun x => 1 * x^k)
    refine ⟨nodes.trans (recover_nodes _ _), ?_⟩
    unfold line tower
    rw [mass]
    have a := recover_prefix rs (fill 0) hd k hk
    have b := recover_prefix rs (fill 1) hd k hk
    unfold tower at a b
    rw [← a, ← b]
    unfold fill
    split <;> grind
  change _ ↔ ∃ t, P (line t)
  constructor
  · rintro ⟨xs, nodes, hp, h⟩
    let t := tower (fun _ => 1) j xs
    refine ⟨t, ?_⟩
    have unique (ys : List (K × K)) (hn : ys.map Prod.fst = rs)
        (hm : ∀ k < rs.length, fill t k = tower (fun _ => 1) k ys) :
        recover rs (fill t) = ys := by
      rw [← hn] at hd hm ⊢
      exact recover_unique ys _ hd (fun k hk => hm k (by simpa))
    rw [← unique (line t) (spec t j hj).1 (fun k hk => (spec t k hk).2),
      unique xs nodes (by
        intro k hk
        by_cases e : k = j
        · simp [fill, e, t]
        · simpa [fill, e] using h k hk e)]
    exact hp
  · rintro ⟨t, hp⟩
    exact ⟨line t, (spec t j hj).1, hp, fun k hk ne => by
      simpa [fill, ne] using (spec t k hk).2⟩

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K]

/-- Each recurrence window restricts an affine family by one linear equation. -/
theorem rootValue_affine (rs : List K) (u v : Nat → K) (t : K) :
    rootValue (fun k => u k + t * v k) rs =
      rootValue u rs + t * rootValue v rs := by
  induction rs generalizing u v with
  | nil => rfl
  | cons a rs ih =>
    simp only [rootValue]
    rw [← ih]
    congr 1
    funext k
    grind

/-- Allow a hole anywhere, including beyond the square prefix. -/
def window (rs : List K) (m : Nat → K) (n : Nat) :=
  rootValue (fun k => m (n+k)) rs

def patchMoment (m : Nat → K) (j : Nat) (t : K) (k : Nat) :=
  (if k = j then 0 else m k) + t * (if k = j then 1 else 0)

theorem extended_missing_test (rs : List K) (hd : rs.Nodup) (m : Nat → K)
    (len j : Nat) (full : rs.length ≤ len) (P : List (K × K) → Prop) :
    (∃ xs : List (K × K), xs.map Prod.fst = rs ∧ P xs ∧
      ∀ k < len, k ≠ j → m k = tower (fun _ => 1) k xs) ↔
    ∃ t : K, P (recover rs (patchMoment m j t)) ∧
      ∀ n, n + rs.length < len →
        window rs (fun k => if k = j then 0 else m k) n +
        t * window rs (fun k => if k = j then 1 else 0) n = 0 := by
  have test (t : K) := constrained_grid_test rs hd (patchMoment m j t) len full P
  unfold window
  simp only [patchMoment, rootValue_affine] at test
  constructor
  · rintro ⟨xs, hn, hp, h⟩
    refine ⟨_, (test (tower (fun _ => 1) j xs)).mp ⟨xs, hn, hp, ?_⟩⟩
    intro k hk
    by_cases e : k = j
    · simp [e] <;> grind
    · simp [e, h k hk e] <;> grind
  · rintro ⟨t, ht⟩
    obtain ⟨xs, hn, hp, h⟩ := (test t).mpr ht
    exact ⟨xs, hn, hp, fun k hk e => by have := h k hk; grind⟩

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Division-free dual obstruction. The two affine inequalities may come
from cardinal masses or either sign of a vanishing recurrence window. -/
theorem incompatible_bounds (a b c d : R) (hb : 0 ≤ b) (hd : d ≤ 0)
    (cross : b*c < d*a) :
    ¬ ∃ t : R, 0 ≤ a + t*b ∧ 0 ≤ c + t*d := by
  rintro ⟨t, h, k⟩
  have left := OrderedRing.mul_nonneg (show 0 ≤ -d by grind) h
  have right := OrderedRing.mul_nonneg hb k
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K]

/-- Two erased entries give a plane of candidate records. Each recurrence
window cuts out a linear equation in the two parameters. -/
theorem two_missing_test (rs : List K) (hd : rs.Nodup) (m : Nat → K)
    (len i j : Nat) (ne : i ≠ j) (full : rs.length ≤ len)
    (P : List (K × K) → Prop) :
    let u := fun k => if k = i ∨ k = j then (0 : K) else m k
    let e := fun h k => if k = h then (1 : K) else 0
    (∃ xs : List (K × K), xs.map Prod.fst = rs ∧ P xs ∧
      ∀ k < len, k ≠ i → k ≠ j → m k = tower (fun _ => 1) k xs) ↔
    ∃ s t : K, P (recover rs (fun k => u k + s * e i k + t * e j k)) ∧
      ∀ n, n + rs.length < len →
        window rs u n + s * window rs (e i) n + t * window rs (e j) n = 0 := by
  intro u e
  have test (s t : K) := constrained_grid_test rs hd
    (fun k => u k + s * e i k + t * e j k) len full P
  unfold window
  simp only [rootValue_affine] at test
  constructor
  · rintro ⟨xs, hn, hp, h⟩
    refine ⟨_, _, (test (tower (fun _ => 1) i xs)
      (tower (fun _ => 1) j xs)).mp ⟨xs, hn, hp, ?_⟩⟩
    intro k hk
    specialize h k hk
    unfold u e
    grind
  · rintro ⟨s, t, ht⟩
    obtain ⟨xs, hn, hp, h⟩ := (test s t).mpr ht
    refine ⟨xs, hn, hp, ?_⟩
    intro k hk hi hj
    specialize h k hk
    unfold u e at h
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Eliminating t preserves a necessary inequality on s, including
when one of the original constraints is independent of t. -/
theorem project_pair (a b c d e f s t : R) (hc : 0 ≤ c) (hf : f ≤ 0)
    (h : 0 ≤ a + s*b + t*c) (k : 0 ≤ d + s*e + t*f) :
    0 ≤ c*d - f*a + s*(c*e - f*b) := by
  have left := OrderedRing.mul_nonneg (show 0 ≤ -f by grind) h
  have right := OrderedRing.mul_nonneg hc k
  grind

/-- A recurrence pivot gives exact elimination for all inequalities
at once. Orient the equality so its last coefficient is positive. -/
theorem project_pivot {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] {ι : Type} (a b c : K) (hc : 0 < c)
    (d e f : ι → K) (s : K) :
    (∃ t, a + s*b + t*c = 0 ∧ ∀ i, 0 ≤ d i + s*e i + t*f i) ↔
    ∀ i, 0 ≤ c*d i - f i*a + s*(c*e i - f i*b) := by
  have eq (t : K) (h : a + s*b + t*c = 0) (i : ι) :
      c*(d i + s*e i + t*f i) = c*d i - f i*a + s*(c*e i - f i*b) := by grind
  constructor
  · rintro ⟨t, h, k⟩ i
    rw [← eq t h i]
    exact OrderedRing.mul_nonneg (by grind) (k i)
  · intro k
    let t := -(a + s*b) / c
    have h : a + s*b + t*c = 0 := by
      unfold t
      grind
    refine ⟨t, h, ?_⟩
    intro i
    specialize k i
    rw [← eq t h i] at k
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).mp
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem finite_floor (xs : List R) :
    ∃ t, ∀ x ∈ xs, t ≤ x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases h : t ≤ x
    · exact ⟨t, by grind⟩
    · exact ⟨x, by grind⟩

/-- Exact elimination after normalizing slopes to ±1. The lists contain
the constant parts at fixed s. Zero slopes pass through unchanged. -/
theorem project_normalized (pos neg flat : List R) :
    (∃ t : R, (∀ a ∈ pos, 0 ≤ a + t) ∧ (∀ b ∈ neg, 0 ≤ b - t) ∧
      (∀ c ∈ flat, 0 ≤ c)) ↔
    (∀ a ∈ pos, ∀ b ∈ neg, 0 ≤ a + b) ∧ (∀ c ∈ flat, 0 ≤ c) := by
  constructor
  · rintro ⟨t, hp, hn, hz⟩
    exact ⟨by grind, hz⟩
  · rintro ⟨h, hz⟩
    induction pos with
    | nil =>
      obtain ⟨t, ht⟩ := finite_floor neg
      exact ⟨t, by simp, by grind, hz⟩
    | cons a xs ih =>
      obtain ⟨t, hp, hn, _⟩ := ih (by grind)
      by_cases ha : 0 ≤ a + t
      · exact ⟨t, by grind, hn, hz⟩
      · exact ⟨-a, by grind, by grind, hz⟩

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Fourier–Motzkin elimination without slope normalization. A row (a,b)
means a + t*b ≥ 0. The pair tests contain no divisions. -/
theorem project_rows (rows : List (K × K)) :
    (∃ t : K, ∀ r ∈ rows, 0 ≤ r.1 + t*r.2) ↔
    (∀ r ∈ rows, r.2 = 0 → 0 ≤ r.1) ∧
    (∀ r ∈ rows, ∀ q ∈ rows, 0 < r.2 → q.2 < 0 →
      0 ≤ r.2*q.1 - q.2*r.1) := by
  constructor
  · rintro ⟨t, ht⟩
    constructor
    · intro r hr h
      have := ht r hr; grind
    · intro r hr q hq hp hn
      have u := OrderedRing.mul_nonneg (show 0 ≤ r.2 by grind) (ht q hq)
      have v := OrderedRing.mul_nonneg (show 0 ≤ -q.2 by grind) (ht r hr)
      grind
  · rintro ⟨hz, hp⟩
    induction rows with
    | nil => exact ⟨0, by simp⟩
    | cons r rs ih =>
      obtain ⟨t, ht⟩ := ih (by grind) (by grind)
      by_cases ok : 0 ≤ r.1 + t*r.2
      · exact ⟨t, by grind⟩
      have nz : r.2 ≠ 0 := by grind
      let s := -r.1 / r.2
      have eq : r.1 + s*r.2 = 0 := by unfold s; grind
      refine ⟨s, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with h | h
      · subst q; grind
      have old := ht q h
      have cross : r.2*(q.1 + s*q.2) = r.2*q.1 - q.2*r.1 := by grind
      by_cases pos : 0 < r.2
      · by_cases neg : q.2 < 0
        · have pair := hp r (by simp) q (by simp [h]) pos neg
          apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
          grind
        · have st : t ≤ s := by
            apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
            grind
          have := OrderedRing.mul_nonneg (show 0 ≤ s-t by grind) (show 0 ≤ q.2 by grind)
          grind
      · have neg : 0 < -r.2 := by grind
        by_cases qp : 0 < q.2
        · have pair := hp q (by simp [h]) r (by simp) qp (by grind)
          apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left neg).mp
          grind
        · have st : s ≤ t := by
            apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left neg).mp
            grind
          have := OrderedRing.mul_nonneg (show 0 ≤ t-s by grind) (show 0 ≤ -q.2 by grind)
          grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- A pointwise minorant gives a dual bound. Exactly the positive masses
must lie in the contact set for the bound to be attained. -/
theorem payoff_contact (xs : List (K × K)) (f g : K → K)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hg : ∀ z ∈ xs, g z.1 ≤ f z.1) :
    moment g xs ≤ moment f xs ∧
    (moment g xs = moment f xs ↔
      ∀ z ∈ xs, 0 < z.2 → g z.1 = f z.1) := by
  induction xs with
  | nil => simp [moment]
  | cons z zs ih =>
    obtain ⟨le, eq⟩ := ih (by grind) (by grind)
    have w := hw z (by simp)
    have h := hg z (by simp)
    have slack := OrderedRing.mul_nonneg w (show 0 ≤ f z.1 - g z.1 by grind)
    have contact : z.2 * g z.1 = z.2 * f z.1 ↔
        (0 < z.2 → g z.1 = f z.1) := by
      constructor
      · intro e hp
        have rev : f z.1 ≤ g z.1 := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp (by grind)
        grind
      · intro he
        by_cases hp : 0 < z.2
        · rw [he hp]
        · have hz : z.2 = 0 := by grind
          grind
    simp only [moment]
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Transfer a signed interpolation error bound to any feasible list.
For an upper endpoint use the negated objective and majorant. -/
theorem payoff_stability (xs : List (K × K)) (f g a p : K → K) (C : K)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (he : ∀ z ∈ xs, a z.1 - p z.1 ≤ C * (f z.1 - g z.1)) :
    moment a xs - moment p xs ≤ C * (moment f xs - moment g xs) := by
  induction xs with
  | nil => simp [moment] <;> grind
  | cons z zs ih =>
    have tail := ih (by grind) (by grind)
    have head := (payoff_contact [z] (fun x => C * (f x - g x))
      (fun x => a x - p x) (by grind) (by grind)).1
    simp only [moment] at head ⊢
    grind

/-- If the interpolant has fixed expectation, the error is measured
from the optimizer itself, including when the objective gap vanishes. -/
theorem optimizer_stability (xs ys : List (K × K)) (f g a p : K → K) (C : K)
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hy : ∀ z ∈ ys, a z.1 = p z.1)
    (hp : moment p xs = moment p ys)
    (hg : moment g xs = moment f ys)
    (he : ∀ z ∈ xs, a z.1 - p z.1 ≤ C * (f z.1 - g z.1)) :
    moment a xs - moment a ys ≤ C * (moment f xs - moment f ys) := by
  have eq : moment a ys = moment p ys := by
    clear hp hg
    induction ys with
    | nil => rfl
    | cons z zs ih =>
      simp only [moment, hy z (by simp), ih (by grind)]
  rw [eq, ← hp, ← hg]
  exact payoff_stability xs f g a p C hw he

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Each entry gives a nonnegative coefficient, a direction length and
an oriented payoff cost. Lengths add for a sign-compatible decomposition. -/
def directionSum (f : K × K → K) : List (K × (K × K)) → K
  | [] => 0
  | (t,d) :: ds => t * f d + directionSum f ds

theorem direction_bound (ds : List (K × (K × K))) (C : K)
    (ht : ∀ z ∈ ds, 0 ≤ z.1)
    (hc : ∀ z ∈ ds, z.2.1 ≤ C * z.2.2) :
    directionSum Prod.fst ds ≤ C * directionSum Prod.snd ds := by
  induction ds with
  | nil => simp [directionSum] <;> grind
  | cons z zs ih =>
    have tail := ih (by grind) (by grind)
    have pos := ht z (by simp)
    have bound := hc z (by simp)
    have head : z.1 * z.2.1 ≤ z.1 * (C * z.2.2) := by
      by_cases h : 0 < z.1
      · exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left h).mpr bound
      · have : z.1 = 0 := by grind
        grind
    simp only [directionSum]
    grind

/-- A realized positive step along a tight direction forces every
admissible competitor constant to dominate the candidate. -/
theorem sharp_step {t len cost C B : K} (ht : 0 < t) (hp : 0 < cost)
    (tight : len = C * cost) (valid : t * len ≤ B * (t * cost)) :
    C ≤ B := by
  have h : C * cost ≤ B * cost :=
    (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp (by grind)
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp (by grind)

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Largest feasible subtraction along a signed vector with a positive entry.
The auxiliary alternative handles prefixes with no blocking coordinate. -/
theorem blocking_step (s : List I) (x d : I → K)
    (hx : ∀ i ∈ s, 0 < x i) (hd : ∃ i ∈ s, 0 < d i) :
    ∃ t : K, 0 < t ∧ (∀ i ∈ s, 0 ≤ x i - t*d i) ∧
      ∃ i ∈ s, x i - t*d i = 0 := by
  induction s with
  | nil => simp at hd
  | cons a s ih =>
    have ha := hx a (by simp)
    have free (i : I) (hi : 0 < x i) (h : ¬ 0 < d i) (t : K) (ht : 0 < t) :
        0 ≤ x i - t*d i := by
      have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ -d i by grind)
      grind
    by_cases b : ∃ i ∈ s, 0 < d i
    · obtain ⟨t, ht, ok, i, hi, eq⟩ := ih (by grind) b
      by_cases h : 0 ≤ x a - t*d a
      · exact ⟨t, ht, by grind, i, by simp [hi], eq⟩
      have p : 0 < d a := by
        apply Classical.byContradiction
        intro hn
        exact h (free a ha hn t ht)
      let u := x a / d a
      have e : u*d a = x a := by unfold u; grind
      have up : 0 < u := by
        apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left p).mp
        grind
      have ut : u ≤ t := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
        grind
      refine ⟨u, up, ?_, a, by simp, by grind⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      by_cases q : 0 < d j
      · have := OrderedRing.mul_nonneg (show 0 ≤ t-u by grind) (show 0 ≤ d j by grind)
        specialize ok j hj
        grind
      exact free j (hx j (by simp [hj])) q u up
    · have p : 0 < d a := by grind
      let u := x a / d a
      have e : u*d a = x a := by unfold u; grind
      have up : 0 < u := by
        apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left p).mp
        grind
      refine ⟨u, up, ?_, a, by simp, by grind⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · grind
      exact free j (hx j (by simp [hj])) (fun h => b ⟨j,hj,h⟩) u up

private theorem nvZero : (0 : K) ≤ 0 := by grind
private theorem irrZero : ¬ (0 : K) < 0 := by grind
private theorem absent {a : K} (h : 0 ≤ a) (n : ¬ 0 < a) : a = 0 := by grind

private theorem vanish (t : K) {a b : K} (h : a = 0) (e : b = 0) :
    a - t*b = 0 := by grind

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem stays {a b : K} (t : K) (h : 0 < a) (e : b = 0) :
    0 < a - t*b := by grind

private theorem pos_mem {p : Prop} {a : K} (h : ¬p → a = 0) :
    (p ∧ 0 < a) ↔ 0 < a := by grind

/-- Work in one orthant, absorbing signs into the kernel columns.
Any property closed under positive recombination extends from circuits. -/
theorem circuit_induction (ker P : (I → K) → Prop)
    (sub : ∀ x d t, ker x → ker d → ker (fun i => x i - t*d i))
    (join : ∀ x d (t : K), 0 < t → P d → P (fun i => x i - t*d i) → P x)
    (zero : P (fun _ => 0))
    (base : ∀ x, ker x → (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
      (∀ d, ker d → (∀ i, x i = 0 → d i = 0) → (∃ i, 0 < d i) →
        ∀ i, 0 < x i → d i ≠ 0) → P x)
    (s : List I) (x : I → K) (hk : ker x) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, i ∈ s ↔ 0 < x i) : P x := by
  classical
  suffices aux : ∀ n : Nat, ∀ (l : List I) (v : I → K), l.length ≤ n →
      ker v → (∀ i, 0 ≤ v i) → (∀ i, i ∈ l ↔ 0 < v i) → P v from
    aux s.length s x (Nat.le_refl _) hk hn hs
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l v hl kv nv sv
    by_cases nz : ∃ i, 0 < v i
    case neg =>
      have e : v = fun _ => 0 := by
        funext i
        exact absent (nv i) (fun p => nz ⟨i,p⟩)
      rw [e]; exact zero
    by_cases minimal : ∀ d, ker d → (∀ i, v i = 0 → d i = 0) →
        (∃ i, 0 < d i) → ∀ i, 0 < v i → d i ≠ 0
    · exact base v kv nv nz minimal
    have smaller (d : I → K) (kd : ker d) (sd : ∀ i, v i = 0 → d i = 0)
        (pd : ∃ i, 0 < d i) :
        ∃ t : K, 0 < t ∧ P (fun i => v i - t*d i) ∧
          ∀ i, 0 ≤ v i - t*d i := by
      obtain ⟨j,hj⟩ := pd
      have vj : 0 < v j := by
        apply Classical.byContradiction
        intro h
        have e := sd j (absent (nv j) h)
        rw [e] at hj
        exact irrZero hj
      obtain ⟨t,ht,ok,a,ha,eq⟩ := blocking_step l v d
        (fun i => (sv i).mp) ⟨j,(sv j).mpr vj,hj⟩
      let y := fun i => v i - t*d i
      have off (i) (h : i ∉ l) : y i = 0 := by
        have e := absent (nv i) (fun p => h ((sv i).mpr p))
        exact vanish t e (sd i e)
      have ny (i) : 0 ≤ y i := by
        by_cases h : i ∈ l
        · exact ok i h
        rw [off i h]; exact nvZero
      let f := fun i => decide (0 < y i)
      have lt : (l.filter f).length < n := by
        have ne : (l.filter f).length ≠ l.length := by
          intro e
          have h := List.length_filter_eq_length_iff.mp e a ha
          simp only [f,y,eq,decide_eq_true_eq] at h
          exact irrZero h
        have := List.length_filter_le f l
        exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne this ne) hl
      refine ⟨t, ht, ih _ lt (l.filter f) y (Nat.le_refl _) (sub v d t kv kd) ny ?_, ny⟩
      intro i
      simp only [List.mem_filter, f, decide_eq_true_eq]
      exact pos_mem (off i)
    apply Classical.byContradiction
    intro bad
    apply minimal
    intro d kd sd pd a ha eq
    obtain ⟨t,ht,py,ny⟩ := smaller d kd sd pd
    have pos : 0 < v a - t*d a := stays t ha eq
    obtain ⟨u,hu,pz,_⟩ := smaller _ (sub v d t kv kd)
      (fun i h => vanish t h (sd i h)) ⟨a,pos⟩
    exact bad (join v _ u hu py pz)

/-- Apply the induction to a linear slack, for example C times oriented
cost minus the signed sum representing L1 on the chosen orthant. -/
theorem circuit_slack (ker : (I → K) → Prop) (F : (I → K) → K)
    (sub : ∀ x d t, ker x → ker d → ker (fun i => x i - t*d i))
    (linear : ∀ x d t, F (fun i => x i - t*d i) = F x - t*F d)
    (base : ∀ x, ker x → (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
      (∀ d, ker d → (∀ i, x i = 0 → d i = 0) → (∃ i, 0 < d i) →
        ∀ i, 0 < x i → d i ≠ 0) → 0 ≤ F x)
    (s : List I) (x : I → K) (hk : ker x) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, i ∈ s ↔ 0 < x i) : 0 ≤ F x := by
  refine circuit_induction ker (fun v => 0 ≤ F v) sub ?_ ?_ base s x hk hn hs
  · intro v d t ht hd hr
    rw [linear] at hr
    have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) hd
    grind
  · have h := linear (fun _ => 0) (fun _ => 0) 1
    have e : (fun _ : I => (0 : K) - 1*0) = (fun _ => 0) := by funext; grind
    rw [e] at h
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K I J : Type} [Field K]

def rowEval (a x : I → K) : List I → K
  | [] => 0
  | i :: l => a i * x i + rowEval a x l

theorem rowEval_sub (a x d : I → K) (t : K) (l : List I) :
    rowEval a (fun i => x i - t*d i) l = rowEval a x l - t * rowEval a d l := by
  induction l with
  | nil => simp [rowEval]; grind
  | cons i l ih => simp only [rowEval, ih]; grind

/-- The columns are multiplied by the signs of the displacement. -/
def signedKernel (l : List I) (A : J → I → K) (σ x : I → K) :=
  ∀ j, rowEval (fun i => A j i * σ i) x l = 0

theorem rowEval_sign (a σ x : I → K) (l : List I) :
    rowEval (fun i => a i * σ i) x l = rowEval a (fun i => σ i * x i) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [rowEval, ih]; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Circuit tests imply the L1 estimate for any signed displacement
written as σ times nonnegative magnitudes x. Rows can be arbitrary
observed powers. The list l should enumerate coordinates once. -/
theorem signed_circuit_bound (l : List I) (A : J → I → K) (σ f x : I → K) (C : K)
    (test : ∀ y, signedKernel l A σ y → (∀ i, 0 ≤ y i) → (∃ i, 0 < y i) →
      (∀ d, signedKernel l A σ d → (∀ i, y i = 0 → d i = 0) → (∃ i, 0 < d i) →
        ∀ i, 0 < y i → d i ≠ 0) →
      rowEval (fun _ => 1) y l ≤ C * rowEval f (fun i => σ i * y i) l)
    (hk : ∀ j, rowEval (A j) (fun i => σ i * x i) l = 0)
    (hn : ∀ i, 0 ≤ x i) (cover : ∀ i, i ∈ l) :
    rowEval (fun _ => 1) x l ≤ C * rowEval f (fun i => σ i * x i) l := by
  classical
  let F := fun y => C * rowEval (fun i => f i * σ i) y l - rowEval (fun _ => 1) y l
  have sub : ∀ y d t, signedKernel l A σ y → signedKernel l A σ d →
      signedKernel l A σ (fun i => y i - t*d i) := by
    intro y d t hy hd j
    rw [rowEval_sub, hy j, hd j]
    grind
  have lin : ∀ y d t, F (fun i => y i - t*d i) = F y - t*F d := by
    intro y d t
    simp only [F, rowEval_sub]
    grind
  have h : 0 ≤ F x := by
    refine circuit_slack (signedKernel l A σ) F sub lin ?_
      (l.filter fun i => decide (0 < x i)) x ?_ hn ?_
    · intro y hy ny py m
      have := test y hy ny py m
      unfold F
      rw [rowEval_sign]
      grind
    · intro j
      rw [rowEval_sign, hk j]
    · intro i
      simp [cover i]
  unfold F at h
  rw [rowEval_sign] at h
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The worst box perturbation is attained simultaneously at all coordinates. -/
theorem box_loss (l : List I) (σ x f e : I → K) (r : K)
    (hn : ∀ i, 0 ≤ x i) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (he : ∀ i, -r ≤ e i ∧ e i ≤ r) :
    rowEval f (fun i => σ i * x i) l - r * rowEval (fun _ => 1) x l ≤
      rowEval (fun i => f i + e i) (fun i => σ i * x i) l := by
  induction l with
  | nil => simp [rowEval]; grind
  | cons i l ih =>
    have h := he i
    have hp := OrderedRing.mul_nonneg (show 0 ≤ r + e i by grind) (hn i)
    have hm := OrderedRing.mul_nonneg (show 0 ≤ r - e i by grind) (hn i)
    simp only [rowEval]
    rcases hs i with hi | hi <;> rw [hi] <;> grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem box_attained (l : List I) (σ x f : I → K) (r : K)
    (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    rowEval (fun i => f i - r * σ i) (fun i => σ i * x i) l =
      rowEval f (fun i => σ i * x i) l - r * rowEval (fun _ => 1) x l := by
  induction l with
  | nil => simp [rowEval]; grind
  | cons i l ih =>
    simp only [rowEval, ih]
    rcases hs i with hi | hi <;> rw [hi] <;> grind

/-- Apply to the conclusion of signed_circuit_bound. -/
theorem robust_gap (l : List I) (σ x f e : I → K) (C r : K)
    (hn : ∀ i, 0 ≤ x i) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (he : ∀ i, -r ≤ e i ∧ e i ≤ r) (hc : 0 ≤ C)
    (bound : rowEval (fun _ => 1) x l ≤ C * rowEval f (fun i => σ i * x i) l) :
    (1 - C*r) * rowEval (fun _ => 1) x l ≤
      C * rowEval (fun i => f i + e i) (fun i => σ i * x i) l := by
  have h := box_loss l σ x f e r hn hs he
  have aux : ∀ a b : K, a ≤ b → C*a ≤ C*b := by
    intro a b hab
    have := OrderedRing.mul_nonneg hc (show 0 ≤ b-a by grind)
    grind
  have := aux _ _ h
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K I J : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem mode_pairing (l : List I) (m : List J) (B : J → I → K)
    (f d : I → K) (e : J → K) :
    rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l =
      rowEval f d l + rowEval e (fun j => rowEval (B j) d l) m := by
  have add (a b : I → K) (t : K) :
      rowEval (fun i => a i + t*b i) d l = rowEval a d l + t * rowEval b d l := by
    induction l with
    | nil => simp [rowEval]; grind
    | cons i l ih => simp only [rowEval, ih]; grind
  induction m with
  | nil => simp [rowEval, show ∀ z : K, z + 0 = z by grind]
  | cons j m ih =>
    simp only [rowEval]
    have h (i : I) : f i + (e j * B j i + rowEval e (fun k => B k i) m) =
        f i + rowEval e (fun k => B k i) m + e j * B j i := by grind
    simp only [h]
    rw [add, ih]
    grind

/-- A box in coefficient space induces a zonotope in payoff space.
The signed magnitudes describe the mode responses, including cancellations. -/
theorem mode_robust_iff (l : List I) (m : List J) (B : J → I → K)
    (f d : I → K) (σ x : J → K) (r : K) (hr : 0 ≤ r)
    (hn : ∀ j, 0 ≤ x j) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (resp : ∀ j, rowEval (B j) d l = σ j * x j) :
    (∀ e : J → K, (∀ j, -r ≤ e j ∧ e j ≤ r) →
      0 ≤ rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l) ↔
    r * rowEval (fun _ => 1) x m ≤ rowEval f d l := by
  have hz : rowEval (fun _ => (0 : K)) (fun j => σ j * x j) m = 0 := by
    induction m with
    | nil => rfl
    | cons j m ih => simp [rowEval, ih]; grind
  constructor
  · intro h
    specialize h (fun j => 0 - r * σ j) (by
      intro j
      rcases hs j with hj | hj <;> rw [hj] <;> grind)
    rw [mode_pairing, funext resp, box_attained m σ x (fun _ => 0) r hs, hz] at h
    grind
  · intro bound e he
    have h := box_loss m σ x (fun _ => 0) e r hn hs he
    rw [hz] at h
    simp only [show ∀ z : K, 0 + z = z by grind] at h
    rw [mode_pairing, funext resp]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem center_response {H : Type} (rows : List H) (A : H → J → K) (c : H → K)
    (l : List I) (m : List J) (B : J → I → K) (d : I → K) (v : J → K)
    (resp : ∀ j, rowEval (B j) d l = rowEval c (fun h => A h j) rows + v j)
    (e : J → K) (he : ∀ h, rowEval e (A h) m = 0) :
      rowEval e (fun j => rowEval (B j) d l) m =
        rowEval e v m := by
    have swap (v : J → K) (s : List J) : rowEval e v s = rowEval v e s := by
      induction s with
      | nil => rfl
      | cons j s ih => simp only [rowEval, ih]; grind
    have vanish (s : List H) : rowEval c (fun h => rowEval (A h) e m) s = 0 := by
      induction s with
      | nil => rfl
      | cons h s ih => rw [rowEval, ih, ← swap, he]; grind
    have eq (j : J) : rowEval (B j) d l =
        v j + rowEval c (fun h => A h j) rows := by rw [resp]; grind
    rw [funext eq, swap, mode_pairing, vanish, swap v]
    grind

/-- Exact worst loss for asymmetric mode intervals, allowing zero widths. -/
theorem interval_mode_iff {H : Type} (rows : List H) (A : H → J → K) (c : H → K)
    (l : List I) (m : List J) (B : J → I → K)
    (f d : I → K) (lo hi v t : J → K) (r : K) (hr : 0 ≤ r)
    (resp : ∀ j, rowEval (B j) d l = rowEval c (fun h => A h j) rows + v j)
    (ht : ∀ j, lo j ≤ t j ∧ t j ≤ hi j) (hb : ∀ h, rowEval t (A h) m = 0)
    (sat : ∀ j, (0 ≤ v j ∧ t j = lo j) ∨ (v j ≤ 0 ∧ t j = hi j) ∨ v j = 0) :
    (∀ e : J → K, (∀ j, r * lo j ≤ e j ∧ e j ≤ r * hi j) →
      (∀ h, rowEval e (A h) m = 0) →
      0 ≤ rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l) ↔
    0 ≤ rowEval f d l + r * rowEval t v m := by
  have center := center_response rows A c l m B d v resp
  constructor
  · intro h
    have scale (w : J → K) (s : List J) :
        rowEval (fun j => r * t j) w s = r * rowEval t w s := by
      induction s with
      | nil => simp [rowEval]; grind
      | cons j s ih => simp only [rowEval, ih]; grind
    have bal : ∀ h, rowEval (fun j => r * t j) (A h) m = 0 := by intro h; rw [scale, hb]; grind
    specialize h (fun j => r * t j) (by
      intro j
      have hj := ht j
      have h₁ := OrderedRing.mul_nonneg hr (show 0 ≤ t j - lo j by grind)
      have h₂ := OrderedRing.mul_nonneg hr (show 0 ≤ hi j - t j by grind)
      grind) bal
    rw [mode_pairing, center _ bal, scale] at h
    exact h
  · intro bound e he bal
    have term (j : J) : 0 ≤ (e j - r * t j) * v j := by
      have hj := he j
      rcases sat j with h | h | h
      · exact OrderedRing.mul_nonneg (by grind) h.1
      · have := OrderedRing.mul_nonneg (show 0 ≤ r * t j - e j by grind)
          (show 0 ≤ -v j by grind)
        grind
      · grind
    have total (s : List J) : r * rowEval t v s ≤ rowEval e v s := by
      induction s with
      | nil => simp [rowEval]; grind
      | cons j s ih => simp only [rowEval]; have := term j; grind
    rw [mode_pairing, center _ bal]
    have := total m
    grind

/-- Certificate for a box intersected with a family of conservation equations. -/
theorem constrained_mode_iff {H : Type} (rows : List H) (A : H → J → K) (c : H → K)
    (l : List I) (m : List J) (B : J → I → K)
    (f d : I → K) (σ x t : J → K) (r : K) (hr : 0 ≤ r)
    (hn : ∀ j, 0 ≤ x j) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (resp : ∀ j, rowEval (B j) d l = rowEval c (fun h => A h j) rows + σ j * x j)
    (ht : ∀ j, -1 ≤ t j ∧ t j ≤ 1) (hb : ∀ h, rowEval t (A h) m = 0)
    (sat : ∀ j, t j * (σ j * x j) = x j) :
    (∀ e : J → K, (∀ j, -r ≤ e j ∧ e j ≤ r) → (∀ h, rowEval e (A h) m = 0) →
      0 ≤ rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l) ↔
    r * rowEval (fun _ => 1) x m ≤ rowEval f d l := by
  have center := center_response rows A c l m B d (fun j => σ j * x j) resp
  constructor
  · intro h
    have scale (v : J → K) (s : List J) :
        rowEval (fun j => -r * t j) v s = -r * rowEval t v s := by
      induction s with
      | nil => simp [rowEval]; grind
      | cons j s ih => simp only [rowEval, ih]; grind
    have hit (s : List J) : rowEval t (fun j => σ j * x j) s =
        rowEval (fun _ => 1) x s := by
      induction s with
      | nil => rfl
      | cons j s ih => simp only [rowEval, ih, sat]; grind
    have bal : ∀ h, rowEval (fun j => -r * t j) (A h) m = 0 := by intro h; rw [scale, hb]; grind
    specialize h (fun j => -r * t j) (by
      intro j
      have hj := ht j
      have h₁ := OrderedRing.mul_nonneg hr (show 0 ≤ 1 - t j by grind)
      have h₂ := OrderedRing.mul_nonneg hr (show 0 ≤ 1 + t j by grind)
      grind) bal
    rw [mode_pairing, center _ bal, scale, hit] at h
    grind
  · intro bound e he bal
    rw [mode_pairing, center _ bal]
    have h := box_loss m σ x (fun _ => 0) e r hn hs he
    have hz (s : List J) : rowEval (fun _ => (0 : K)) (fun j => σ j * x j) s = 0 := by
      induction s with
      | nil => rfl
      | cons j s ih => simp [rowEval, ih]; grind
    rw [hz] at h
    simp only [show ∀ z : K, 0 + z = z by grind] at h
    grind

/-- Certificate for a box intersected with one conservation equation. -/
theorem balanced_mode_iff (l : List I) (m : List J) (B : J → I → K)
    (f d : I → K) (a σ x t : J → K) (r c : K) (hr : 0 ≤ r)
    (hn : ∀ j, 0 ≤ x j) (hs : ∀ j, σ j = 1 ∨ σ j = -1)
    (resp : ∀ j, rowEval (B j) d l = c * a j + σ j * x j)
    (ht : ∀ j, -1 ≤ t j ∧ t j ≤ 1) (hb : rowEval t a m = 0)
    (sat : ∀ j, t j * (σ j * x j) = x j) :
    (∀ e : J → K, (∀ j, -r ≤ e j ∧ e j ≤ r) → rowEval e a m = 0 →
      0 ≤ rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l) ↔
    r * rowEval (fun _ => 1) x m ≤ rowEval f d l := by
  simpa using constrained_mode_iff [()] (fun _ => a) (fun _ => c) l m B f d σ x t r hr hn hs
    (by intro j; rw [resp]; simp [rowEval]; grind) ht (fun _ => hb) sat

/-- Coupled bounds on linear measurements of the error. Coordinate bounds
and exact balances can both be included as rows. The signed multipliers
represent the response and select the attained endpoints. -/
theorem band_mode_iff {H : Type} (rows : List H) (A : H → J → K) (c : H → K)
    (l : List I) (m : List J) (B : J → I → K)
    (f d : I → K) (lo hi : H → K) (t : J → K) (r : K) (hr : 0 ≤ r)
    (resp : ∀ j, rowEval (B j) d l = rowEval c (fun h => A h j) rows)
    (ht : ∀ h, lo h ≤ rowEval (A h) t m ∧ rowEval (A h) t m ≤ hi h)
    (sat : ∀ h, (0 ≤ c h ∧ rowEval (A h) t m = lo h) ∨
      (c h ≤ 0 ∧ rowEval (A h) t m = hi h) ∨ c h = 0) :
    (∀ e : J → K, (∀ h, r * lo h ≤ rowEval (A h) e m ∧ rowEval (A h) e m ≤ r * hi h) →
      0 ≤ rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l) ↔
    0 ≤ rowEval f d l + r * rowEval c (fun h => rowEval (A h) t m) rows := by
  have pair (e : J → K) :
      rowEval (fun i => f i + rowEval e (fun j => B j i) m) d l =
      rowEval f d l + rowEval c (fun h => rowEval (A h) e m) rows := by
    have swap (s : List J) : rowEval e (fun j => rowEval (B j) d l) s =
        rowEval (fun j => 0 + rowEval c (fun h => A h j) rows) e s := by
      induction s with
      | nil => rfl
      | cons j s ih => simp only [rowEval, resp]; grind
    have zero (s : List J) : rowEval (fun _ => 0) e s = 0 := by
      induction s with
      | nil => rfl
      | cons j s ih => simp only [rowEval, ih]; grind
    rw [mode_pairing, swap, mode_pairing, zero]
    grind
  constructor
  · intro h
    have scale (a : J → K) (s : List J) :
        rowEval a (fun j => r * t j) s = r * rowEval a t s := by
      induction s with
      | nil => simp [rowEval]; grind
      | cons j s ih => simp only [rowEval, ih]; grind
    specialize h (fun j => r * t j) (by
      intro i
      rw [scale]
      have hi' := ht i
      have := OrderedRing.mul_nonneg hr (show 0 ≤ rowEval (A i) t m - lo i by grind)
      have := OrderedRing.mul_nonneg hr (show 0 ≤ hi i - rowEval (A i) t m by grind)
      grind)
    have total (s : List H) :
        rowEval c (fun i => rowEval (A i) (fun j => r * t j) m) s =
        r * rowEval c (fun i => rowEval (A i) t m) s := by
      induction s with
      | nil => simp [rowEval]; grind
      | cons i s ih => simp only [rowEval, scale]; grind
    rw [pair, total] at h
    exact h
  · intro bound e he
    have term (i : H) : 0 ≤ c i * (rowEval (A i) e m - r * rowEval (A i) t m) := by
      have := he i
      rcases sat i with h | h | h
      · exact OrderedRing.mul_nonneg h.1 (by grind)
      · have := OrderedRing.mul_nonneg (show 0 ≤ -c i by grind)
          (show 0 ≤ r * rowEval (A i) t m - rowEval (A i) e m by grind)
        grind
      · grind
    have total (s : List H) : r * rowEval c (fun i => rowEval (A i) t m) s ≤
        rowEval c (fun i => rowEval (A i) e m) s := by
      induction s with
      | nil => simp [rowEval]; grind
      | cons i s ih => simp only [rowEval]; have := term i; grind
    rw [pair]
    have := total rows
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Domination of an affine competitor on a whole closed segment. -/
theorem regret_segment (a b r s t c d : F) (left : a ≤ r) (right : r ≤ b)
    (ha : s*a-c ≤ t*a-d) (hb : s*b-c ≤ t*b-d) :
    s*r-c ≤ t*r-d := by
  by_cases h : a = b
  · have : r = a := by grind
    rwa [this]
  have p := OrderedRing.mul_nonneg (show 0 ≤ b-r by grind)
    (show 0 ≤ t*a-d-(s*a-c) by grind)
  have q := OrderedRing.mul_nonneg (show 0 ≤ r-a by grind)
    (show 0 ≤ t*b-d-(s*b-c) by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < b-a by grind)
    (show 0 < s*r-c-(t*r-d) by grind)
  grind

/-- The maximal slope certifies the final unbounded interval. -/
theorem regret_tail (a r s t c d : F) (start : a ≤ r) (slope : s ≤ t)
    (ha : s*a-c ≤ t*a-d) : s*r-c ≤ t*r-d := by
  have := OrderedRing.mul_nonneg (show 0 ≤ t-s by grind) (show 0 ≤ r-a by grind)
  grind

/-- One error is shared by all vertices of a mixture. Individual support
bounds suffice even when the vertex maximizers are incompatible. -/
theorem regret_mixture {V E : Type} (vs : List V) (w slope cost : V → F)
    (gain : E → V → F) (allowed : E → Prop) (r bound : F)
    (hw : ∀ v ∈ vs, 0 ≤ w v)
    (mass : rowEval w (fun _ => 1) vs = 1)
    (support : ∀ e, allowed e → ∀ v ∈ vs, gain e v ≤ slope v*r-cost v)
    (dom : ∀ v ∈ vs, slope v*r-cost v ≤ bound)
    (e : E) (he : allowed e) :
    rowEval w (gain e) vs ≤ bound := by
  have aux (l : List V) (sub : ∀ v ∈ l, v ∈ vs) :
      rowEval w (gain e) l ≤ bound * rowEval w (fun _ => 1) l := by
    induction l with
    | nil => simp [rowEval]; grind
    | cons v l ih =>
      have hv := sub v (by simp)
      have h := support e he v hv
      have hd := dom v hv
      have := OrderedRing.mul_nonneg (hw v hv) (show 0 ≤ bound - gain e v by grind)
      specialize ih (by intro x hx; exact sub x (by simp [hx]))
      simp only [rowEval]
      grind
  have h := aux vs (by intro v hv; exact hv)
  rw [mass] at h
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I J : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

private theorem average_le (l : List I) (w f : I → F) (b : F)
    (hn : ∀ i ∈ l, 0 ≤ w i) (mass : rowEval w (fun _ => 1) l = 1)
    (hf : ∀ i ∈ l, f i ≤ b) : rowEval w f l ≤ b := by
  exact regret_mixture l w (fun _ => 0) (fun _ => -b) (fun _ : Unit => f)
    (fun _ => True) 0 b hn mass (by intro _ _ i hi; have := hf i hi; grind)
    (by intros; grind) () trivial

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
private theorem average_swap (l : List I) (m : List J) (w : I → F) (t : J → F)
    (g : I → J → F) :
    rowEval w (fun i => rowEval t (g i) m) l =
    rowEval t (fun j => rowEval w (fun i => g i j) l) m := by
  have zero (a : I → F) (s : List I) : rowEval (fun _ => 0) a s = 0 := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [rowEval, ih]; grind
  have swap (a : I → F) (s : List I) : rowEval w a s = rowEval (fun i => 0 + a i) w s := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [rowEval, ih]; grind
  rw [swap, mode_pairing l m (fun j i => g i j) (fun _ => 0) w t, zero]
  have h (j : J) : rowEval (fun i => g i j) w l = rowEval w (fun i => g i j) l := by
    rw [swap (fun i => g i j)]
    simp only [show ∀ x : F, 0 + x = x by grind]
  simp only [h, show ∀ x : F, 0 + x = x by grind]

/-- A distribution on adversarial scenarios rules out any smaller
uniform regret cap, even for arbitrary mixtures of feasible vertices. -/
theorem minimax_lower (l : List I) (m : List J) (w : I → F) (t : J → F)
    (g : I → J → F) (value cap : F)
    (hw : ∀ i ∈ l, 0 ≤ w i) (mw : rowEval w (fun _ => 1) l = 1)
    (ht : ∀ j ∈ m, 0 ≤ t j) (mt : rowEval t (fun _ => 1) m = 1)
    (dual : ∀ i ∈ l, value ≤ rowEval t (g i) m)
    (primal : ∀ j ∈ m, rowEval w (fun i => g i j) l ≤ cap) :
    value ≤ cap := by
  have hi := average_le m t (fun j => rowEval w (fun i => g i j) l) cap ht mt primal
  rw [← average_swap l m w t g] at hi
  have lo (s : List I) (sub : ∀ i ∈ s, i ∈ l) :
      value * rowEval w (fun _ => 1) s ≤ rowEval w (fun i => rowEval t (g i) m) s := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons i s ih =>
      have h := sub i (by simp)
      have hd := dual i h
      have := OrderedRing.mul_nonneg (hw i h) (show 0 ≤ rowEval t (g i) m - value by grind)
      specialize ih (by intro j hj; exact sub j (by simp [hj]))
      simp only [rowEval]
      grind
  have := lo l (by intros; assumption)
  rw [mw] at this
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Each rival has a nonnegative expected pair slack. -/
theorem pair_slack_nonneg (l : List I) (q : I → F) (g : I → I → F)
    (D : F) (unique : l.Nodup)
    (hn : ∀ i ∈ l, 0 ≤ q i) (mass : rowEval q (fun _ => 1) l = 1)
    (diag : ∀ i ∈ l, g i i = 0)
    (pair : ∀ i ∈ l, ∀ j ∈ l, g i j + g j i ≤ D)
    (i : I) (hi : i ∈ l) :
    0 ≤ D*(1-q i) - rowEval q (g i) l - rowEval q (fun j => g j i) l := by
  classical
  have localBound (i : I) (hi : i ∈ l) (s : List I)
      (sub : ∀ j ∈ s, j ∈ l) (nd : s.Nodup) :
      rowEval q (g i) s + rowEval q (fun j => g j i) s ≤
        D*(rowEval q (fun _ => 1) s - (if i ∈ s then q i else 0)) := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons j s ih =>
      obtain ⟨hj, hs⟩ := List.nodup_cons.mp nd
      specialize ih (by intro k hk; exact sub k (by simp [hk])) hs
      by_cases he : i = j
      · subst j
        simp only [rowEval, diag i hi, List.mem_cons, true_or, ite_true]
        rw [ite_eq_right hj] at ih
        grind
      · have h := sub j (by simp)
        have := OrderedRing.mul_nonneg (hn j h)
          (show 0 ≤ D - (g i j + g j i) by have := pair i hi j h; grind)
        simp only [rowEval, List.mem_cons, he, false_or]
        grind
  have h := localBound i hi l (by intros; assumption) unique
  rw [mass, ite_eq_left hi] at h
  grind

/-- Symmetrizing the losses cancels the nominal payoff. The diagonal
costs nothing, so the bound improves with the collision probability. -/
theorem minimax_collision (l : List I) (q : I → F) (g : I → I → F)
    (z D : F) (unique : l.Nodup)
    (hn : ∀ i ∈ l, 0 ≤ q i) (mass : rowEval q (fun _ => 1) l = 1)
    (dual : ∀ i ∈ l, z ≤ rowEval q (g i) l)
    (diag : ∀ i ∈ l, g i i = 0)
    (pair : ∀ i ∈ l, ∀ j ∈ l, g i j + g j i ≤ D) :
    2*z ≤ D*(1-rowEval q q l) := by
  have aux (s : List I) (sub : ∀ i ∈ s, i ∈ l) :
      2*z * rowEval q (fun _ => 1) s +
        rowEval q (fun i => rowEval q (fun j => g j i) l) s ≤
      D*(rowEval q (fun _ => 1) s - rowEval q q s) +
        rowEval q (fun i => rowEval q (g i) l) s := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons i s ih =>
      have h := sub i (by simp)
      have b := pair_slack_nonneg l q g D unique hn mass diag pair i h
      have a := dual i h
      have := OrderedRing.mul_nonneg (hn i h)
        (show 0 ≤ D*(1-q i) + rowEval q (g i) l - 2*z -
          rowEval q (fun j => g j i) l by grind)
      specialize ih (by intro j hj; exact sub j (by simp [hj]))
      simp only [rowEval]
      grind
  have h := aux l (by intros; assumption)
  rw [mass, ← average_swap l l q q g] at h
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- The diameter deficit splits into probability variance, pair slack
and the excess expected loss of the attack rivals. Here u is 1/k. -/
theorem minimax_deficit (l : List I) (q : I → F) (g : I → I → F)
    (z D u : F) (mass : rowEval q (fun _ => 1) l = 1)
    (uniform : u * rowEval (fun _ => (1 : F)) (fun _ => 1) l = 1) :
    D*(1-u) - 2*z =
      D * rowEval (fun i => q i-u) (fun i => q i-u) l +
      rowEval q (fun i => D*(1-q i) - rowEval q (g i) l -
        rowEval q (fun j => g j i) l) l +
      2 * rowEval q (fun i => rowEval q (g i) l - z) l := by
  have variance (s : List I) :
      rowEval (fun i => q i-u) (fun i => q i-u) s =
      rowEval q q s - 2*u*rowEval q (fun _ => 1) s +
      u*(u*rowEval (fun _ => 1) (fun _ => 1) s) := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons i s ih => simp only [rowEval, ih]; grind
  have split (a b : I → F) (s : List I) :
      rowEval q (fun i => D*(1-q i) - a i - b i) s +
      2 * rowEval q (fun i => a i - z) s =
      (D-2*z)*rowEval q (fun _ => 1) s - D*rowEval q q s +
      rowEval q a s - rowEval q b s := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons i s ih => simp only [rowEval]; grind
  have h := split (fun i => rowEval q (g i) l)
    (fun i => rowEval q (fun j => g j i) l) l
  rw [mass, ← average_swap l l q q g] at h
  have v := variance l
  rw [mass, uniform] at v
  rw [v]
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- For interval payoffs [a i, b i], t caps b i - (b i - a i) * x i.
The primal-dual gap is exactly the sum of two complementary slacks. -/
theorem interval_regret_gap (l : List I) (a b x q : I → F) (t c : F)
    (mx : rowEval x (fun _ => 1) l = 1)
    (mq : rowEval q (fun _ => 1) l = 1) :
    (t - rowEval x a l) - (rowEval q b l - c) =
      rowEval q (fun i => t - b i + (b i - a i)*x i) l +
      rowEval x (fun i => c - a i - (b i - a i)*q i) l := by
  have aux (s : List I) :
      rowEval q (fun i => t - b i + (b i - a i)*x i) s +
      rowEval x (fun i => c - a i - (b i - a i)*q i) s =
      t * rowEval q (fun _ => 1) s - rowEval q b s +
      c * rowEval x (fun _ => 1) s - rowEval x a s := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons i s ih => simp only [rowEval]; grind
  rw [aux, mx, mq]
  grind

/-- A complementary pair certifies the minimum against any other center y
with feasible threshold r. The two residuals quantify its excess regret. -/
theorem interval_regret_optimal (l : List I) (a b x q y : I → F) (t c r : F)
    (mx : rowEval x (fun _ => 1) l = 1)
    (mq : rowEval q (fun _ => 1) l = 1)
    (my : rowEval y (fun _ => 1) l = 1)
    (hq : ∀ i ∈ l, 0 ≤ q i) (hy : ∀ i ∈ l, 0 ≤ y i)
    (dual : ∀ i ∈ l, a i + (b i - a i)*q i ≤ c)
    (cap : ∀ i ∈ l, b i - (b i - a i)*y i ≤ r)
    (tight : ∀ i ∈ l, q i * (t - b i + (b i - a i)*x i) = 0)
    (active : ∀ i ∈ l, x i * (c - a i - (b i - a i)*q i) = 0) :
    t - rowEval x a l ≤ r - rowEval y a l := by
  have zero (u v : I → F) (s : List I) (h : ∀ i ∈ s, u i * v i = 0) :
      rowEval u v s = 0 := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [rowEval, h i (by simp), ih (by grind)]
      grind
  have pos (u v : I → F) (s : List I) (h : ∀ i ∈ s, 0 ≤ u i * v i) :
      0 ≤ rowEval u v s := by
    induction s with
    | nil => simp [rowEval]
    | cons i s ih =>
      have := h i (by simp)
      specialize ih (by grind)
      rw [rowEval]
      grind
  have h := interval_regret_gap l a b x q t c mx mq
  rw [zero _ _ l tight, zero _ _ l active] at h
  have g := interval_regret_gap l a b y q r c my mq
  have p := pos q (fun i => r - b i + (b i - a i)*y i) l
    (by intro i hi; apply OrderedRing.mul_nonneg (hq i hi); have := cap i hi; grind)
  have d := pos y (fun i => c - a i - (b i - a i)*q i) l
    (by intro i hi; apply OrderedRing.mul_nonneg (hy i hi); have := dual i hi; grind)
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- At a fixed threshold, m is the mandatory mass vector. The residual
cost charges only excess mass outside the maximal lower endpoints. -/
theorem interval_profile (l : List I) (a x m : I → F) (t A : F)
    (mass : rowEval x (fun _ => 1) l = 1) :
    t - rowEval x a l =
      t - A + rowEval m (fun i => A - a i) l +
      rowEval (fun i => x i - m i) (fun i => A - a i) l := by
  have split (s : List I) :
      rowEval m (fun i => A - a i) s +
      rowEval (fun i => x i - m i) (fun i => A - a i) s =
      A * rowEval x (fun _ => 1) s - rowEval x a s := by
    induction s with
    | nil => simp [rowEval]; grind
    | cons i s ih => simp only [rowEval]; grind
  have h := split l
  rw [mass] at h
  grind

/-- Exact equality test for the threshold profile, including tied maxima. -/
theorem interval_profile_eq (l : List I) (a x m : I → F) (t A : F)
    (mass : rowEval x (fun _ => 1) l = 1)
    (floor : ∀ i ∈ l, a i ≤ A) (required : ∀ i ∈ l, m i ≤ x i) :
    t - rowEval x a l = t - A + rowEval m (fun i => A - a i) l ↔
      ∀ i ∈ l, x i = m i ∨ a i = A := by
  have aux (s : List I) (sub : ∀ i ∈ s, i ∈ l) :
      0 ≤ rowEval (fun i => x i - m i) (fun i => A - a i) s ∧
      (rowEval (fun i => x i - m i) (fun i => A - a i) s = 0 ↔
        ∀ i ∈ s, x i = m i ∨ a i = A) := by
    induction s with
    | nil => simp [rowEval]
    | cons i s ih =>
      have hi := sub i (by simp)
      have h := OrderedRing.mul_nonneg (show 0 ≤ x i - m i from by
        have := required i hi; grind) (show 0 ≤ A - a i from by
        have := floor i hi; grind)
      specialize ih (by grind)
      rw [rowEval, List.forall_mem_cons]
      have hz : (x i - m i)*(A - a i) = 0 ↔ x i = m i ∨ a i = A := by
        grind
      grind
  have h := aux l (by simp)
  rw [interval_profile l a x m t A mass]
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

private theorem slack_zero (l : List I) (u v : I → F)
    (h : ∀ i ∈ l, 0 ≤ u i * v i) :
    0 ≤ rowEval u v l ∧
      (rowEval u v l = 0 ↔ ∀ i ∈ l, u i * v i = 0) := by
  induction l with
  | nil => simp [rowEval]
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    rw [rowEval, List.forall_mem_cons]
    grind

/-- A single optimal center exposes the entire optimal attack face.
The criterion also works for zero widths and ties. -/
theorem interval_saddle_iff (l : List I) (a b x q : I → F) (t c : F)
    (mx : rowEval x (fun _ => 1) l = 1)
    (mq : rowEval q (fun _ => 1) l = 1)
    (hx : ∀ i ∈ l, 0 ≤ x i) (hq : ∀ i ∈ l, 0 ≤ q i)
    (cap : ∀ i ∈ l, b i - (b i - a i)*x i ≤ t)
    (dual : ∀ i ∈ l, a i + (b i - a i)*q i ≤ c) :
    t - rowEval x a l = rowEval q b l - c ↔
      (∀ i ∈ l, q i = 0 ∨ b i - (b i - a i)*x i = t) ∧
      (∀ i ∈ l, x i = 0 ∨ a i + (b i - a i)*q i = c) := by
  have p := slack_zero l q (fun i => t - b i + (b i - a i)*x i)
    (by intro i hi; apply OrderedRing.mul_nonneg (hq i hi); have := cap i hi; grind)
  have d := slack_zero l x (fun i => c - a i - (b i - a i)*q i)
    (by intro i hi; apply OrderedRing.mul_nonneg (hx i hi); have := dual i hi; grind)
  have gap := interval_regret_gap l a b x q t c mx mq
  constructor
  · intro h
    have hp := p.2.mp (by grind)
    have hd := d.2.mp (by grind)
    constructor
    · intro i hi
      specialize hp i hi
      grind
    · intro i hi
      specialize hd i hi
      grind
  · rintro ⟨hp,hd⟩
    have h := p.2.mpr (by intro i hi; rcases hp i hi with h|h <;> grind)
    have k := d.2.mpr (by intro i hi; rcases hd i hi with h|h <;> grind)
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Above the floor, any two centers attaining the dual value coincide. -/
theorem interval_center_unique (l : List I) (a b x y q : I → F) (t r c : F)
    (width : ∀ i ∈ l, a i ≤ b i) (strict : ∀ i ∈ l, a i < c)
    (mq : rowEval q (fun _ => 1) l = 1) (hq : ∀ i ∈ l, 0 ≤ q i)
    (dual : ∀ i ∈ l, a i + (b i - a i)*q i ≤ c)
    (mx : rowEval x (fun _ => 1) l = 1) (my : rowEval y (fun _ => 1) l = 1)
    (hx : ∀ i ∈ l, 0 ≤ x i) (hy : ∀ i ∈ l, 0 ≤ y i)
    (tx : ∀ i ∈ l, b i - (b i - a i)*x i ≤ t)
    (ty : ∀ i ∈ l, b i - (b i - a i)*y i ≤ r)
    (ex : t - rowEval x a l = rowEval q b l - c)
    (ey : r - rowEval y a l = rowEval q b l - c) :
    ∀ i ∈ l, x i = y i := by
  have compareCenters (u v : I → F) (s : F)
      (mu : rowEval u (fun _ => 1) l = 1) (mv : rowEval v (fun _ => 1) l = 1)
      (hu : ∀ i ∈ l, 0 ≤ u i) (hv : ∀ i ∈ l, 0 ≤ v i)
      (tu : ∀ i ∈ l, b i - (b i - a i)*u i ≤ s)
      (tv : ∀ i ∈ l, b i - (b i - a i)*v i ≤ s)
      (eu : s - rowEval u a l = rowEval q b l - c) :
      ∀ i ∈ l, u i = v i := by
    obtain ⟨tight,active⟩ := (interval_saddle_iff l a b u q s c mu mq hu hq tu dual).mp eu
    have le (i : I) (hi : i ∈ l) : u i ≤ v i := by
      have := hv i hi
      have := strict i hi
      have := width i hi
      have := tv i hi
      specialize tight i hi
      specialize active i hi
      by_cases h : u i ≤ v i
      · exact h
      have pos := OrderedRing.mul_pos (show 0 < b i - a i by grind)
        (show 0 < u i - v i by grind)
      grind
    have diff (k : List I) : rowEval (fun i => v i - u i) (fun _ => 1) k =
        rowEval v (fun _ => 1) k - rowEval u (fun _ => 1) k := by
      induction k with
      | nil => simp [rowEval]; grind
      | cons i k ih => simp only [rowEval, ih]; grind
    have h := (slack_zero l (fun i => v i - u i) (fun _ => 1)
      (by intro i hi; have := le i hi; grind)).2.mp (by rw [diff, mu, mv]; grind)
    intro i hi
    specialize h i hi
    grind
  by_cases h : r ≤ t
  · exact compareCenters x y t mx my hx hy tx (by grind) ex
  · intro i hi
    exact (compareCenters y x r my mx hy hx ty (by grind) ey i hi).symm

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

private theorem mass_mono (l : List I) (u v : I → F)
    (h : ∀ i ∈ l, u i ≤ v i) :
    rowEval u (fun _ => 1) l ≤ rowEval v (fun _ => 1) l := by
  induction l with
  | nil => simp [rowEval]
  | cons i l ih =>
    have := h i (by simp)
    specialize ih (by grind)
    simp only [rowEval]
    grind

/-- A box meets a mass hyperplane exactly when its endpoint masses bracket it. -/
theorem box_mass_iff (l : List I) (lo hi : I → F) (m : F)
    (nd : l.Nodup) (bounds : ∀ i ∈ l, lo i ≤ hi i) :
    (∃ q : I → F, rowEval q (fun _ => 1) l = m ∧
      ∀ i ∈ l, lo i ≤ q i ∧ q i ≤ hi i) ↔
    rowEval lo (fun _ => 1) l ≤ m ∧ m ≤ rowEval hi (fun _ => 1) l := by
  constructor
  · rintro ⟨q, rfl, h⟩
    exact ⟨mass_mono l lo q (fun i hi => (h i hi).1),
      mass_mono l q _ (fun i hi => (h i hi).2)⟩
  classical
  induction l generalizing m with
  | nil =>
    simp only [rowEval]
    intro h
    exact ⟨lo, by grind, by simp⟩
  | cons i l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have sub : ∀ j ∈ l, lo j ≤ hi j := by grind
    have := mass_mono l lo hi sub
    have := bounds i (by simp)
    simp only [rowEval]
    intro h
    let p := if m - rowEval lo (fun _ => 1) l ≤ hi i then
      m - rowEval lo (fun _ => 1) l else hi i
    have hp : lo i ≤ p ∧ p ≤ hi i ∧ rowEval lo (fun _ => 1) l ≤ m-p ∧
        m-p ≤ rowEval hi (fun _ => 1) l := by unfold p; split <;> grind
    obtain ⟨q, mass, ok⟩ := ih (m-p) tail sub hp.2.2
    let v := fun j => if j = i then p else q j
    have eq (k : List I) (hk : i ∉ k) :
        rowEval v (fun _ => 1) k = rowEval q (fun _ => 1) k := by
      induction k with
      | nil => rfl
      | cons j k recHyp =>
        have ne : j ≠ i := by grind
        rw [rowEval, rowEval, recHyp (by grind)]
        simp [v, ne]
    refine ⟨v, ?_, ?_⟩
    · rw [eq l fresh, mass]
      simp only [v, ite_true]
      grind
    · intro j hj
      unfold v
      split <;> grind

/-- Local attack bounds encode dual feasibility and both slackness conditions.
A non-tight rival has the singleton box {0}. -/
def attackAllowed (a b x t c q : F) : Prop :=
  0 ≤ q ∧ a + (b-a)*q ≤ c ∧ (q = 0 ∨ b - (b-a)*x = t) ∧
    (x = 0 ∨ a + (b-a)*q = c)

/-- At a tight rival of positive width the cap is mandatory on the
center support and optional elsewhere. No division is needed. -/
theorem tight_attack_box [DecidableEq F] (a b x t c u q : F) (w : a < b)
    (tight : b - (b-a)*x = t) (cap : a + (b-a)*u = c) (hu : 0 ≤ u) :
    attackAllowed a b x t c q ↔ (if x = 0 then 0 else u) ≤ q ∧ q ≤ u := by
  have lt (r s : F) (h : r < s) : a + (b-a)*r < a + (b-a)*s := by
    have := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < s-r by grind)
    grind
  have le : q ≤ u ↔ a + (b-a)*q ≤ c := by
    by_cases h : q < u
    · have := lt q u h; grind
    by_cases k : u < q
    · have := lt u q k; grind
    grind
  have eq : a + (b-a)*q = c ↔ q = u := by
    by_cases h : q < u
    · have := lt q u h; grind
    grind
  unfold attackAllowed
  split <;> grind

/-- Exact threshold projection for any certified local attack boxes. -/
theorem attack_threshold_iff (l : List I) (a b x lo hi : I → F) (t c : F)
    (nd : l.Nodup) (mx : rowEval x (fun _ => 1) l = 1)
    (hx : ∀ i ∈ l, 0 ≤ x i) (tx : ∀ i ∈ l, b i - (b i-a i)*x i ≤ t)
    (bounds : ∀ i ∈ l, lo i ≤ hi i)
    (box : ∀ i ∈ l, ∀ p, attackAllowed (a i) (b i) (x i) t c p ↔
      lo i ≤ p ∧ p ≤ hi i) :
    (∃ q : I → F, rowEval q (fun _ => 1) l = 1 ∧
      (∀ i ∈ l, 0 ≤ q i) ∧ (∀ i ∈ l, a i + (b i-a i)*q i ≤ c) ∧
      t - rowEval x a l = rowEval q b l - c) ↔
    rowEval lo (fun _ => 1) l ≤ 1 ∧ 1 ≤ rowEval hi (fun _ => 1) l := by
  rw [← box_mass_iff l lo hi 1 nd bounds]
  constructor
  · rintro ⟨q,mq,hq,d,e⟩
    obtain ⟨r,s⟩ := (interval_saddle_iff l a b x q t c mx mq hx hq tx d).mp e
    exact ⟨q,mq,fun i h => (box i h _).mp ⟨hq i h,d i h,r i h,s i h⟩⟩
  · rintro ⟨q,mq,h⟩
    have ok (i) (hi : i ∈ l) := (box i hi _).mpr (h i hi)
    have hq := fun i hi => (ok i hi).1
    have d := fun i hi => (ok i hi).2.1
    exact ⟨q,mq,hq,d,(interval_saddle_iff l a b x q t c mx mq hx hq tx d).mpr
      ⟨fun i hi => (ok i hi).2.2.1, fun i hi => (ok i hi).2.2.2⟩⟩

/-- A filled cap gives an affine upper bound on reduced score.
For a forced cap the reduced score may have either sign. -/
theorem filled_score (u v r d z : F) (cap : v ≤ u + r*d)
    (active : 0 ≤ z ∨ v = u + r*d) :
    z*(v-u) ≤ (z*r)*d := by
  rcases active with h | h
  · have := OrderedRing.mul_nonneg h (show 0 ≤ u+r*d-v by grind)
    grind
  · rw [h]
    have eq : z*(u+r*d-u) = (z*r)*d := by grind
    rw [eq]
    grind

/-- At a filled coordinate equality either preserves the moving cap
or the coordinate is tied at the price. Set r = 0 for an empty slot. -/
theorem reduced_score_tight_iff (u v r d score price : F) :
    (score-price)*(v-u) = ((score-price)*r)*d ↔
      score = price ∨ v = u+r*d := by
  have factor : (score-price)*(v-u) - ((score-price)*r)*d =
      (score-price)*(v-(u+r*d)) := by grind
  constructor
  · intro h
    have zero : (score-price)*(v-(u+r*d)) = 0 := by grind
    by_cases hp : score = price
    · exact .inl hp
    right
    have inv : (score-price)⁻¹ * (score-price) = 1 :=
      Field.inv_mul_cancel (by grind)
    have eq := congrArg (fun x => (score-price)⁻¹ * x) zero
    grind
  · rintro (h | h) <;> rw [h] <;> grind

private theorem priced_bound (l : List I) (q v s slope : I → F) (price d : F)
    (localBound : ∀ i ∈ l, (s i-price)*(v i-q i) ≤ slope i*d) :
    rowEval v s l - rowEval q s l ≤ rowEval slope (fun _ => 1) l*d +
      price*(rowEval v (fun _ => 1) l - rowEval q (fun _ => 1) l) := by
  induction l with
  | nil => simp only [rowEval]; grind
  | cons i l ih =>
    have := localBound i (by simp)
    specialize ih (by grind)
    simp only [rowEval]
    grind

/-- Mass balance cancels the price. -/
theorem attack_score_bound (l : List I) (q v s slope : I → F) (price d : F)
    (mass : rowEval q (fun _ => 1) l = rowEval v (fun _ => 1) l)
    (localBound : ∀ i ∈ l, (s i-price)*(v i-q i) ≤ slope i*d) :
    rowEval v s l - rowEval q s l ≤ rowEval slope (fun _ => 1) l*d := by
  have h := priced_bound l q v s slope price d localBound
  rw [mass] at h
  grind

/-- A competitor ties precisely when the threshold penalty vanishes
and every coordinate attains its reduced-score bound. -/
theorem attack_tie_iff (l : List I) (q v s slope : I → F) (price d : F)
    (mass : rowEval q (fun _ => 1) l = rowEval v (fun _ => 1) l)
    (sign : rowEval slope (fun _ => 1) l*d ≤ 0)
    (localBound : ∀ i ∈ l, (s i-price)*(v i-q i) ≤ slope i*d) :
    rowEval v s l = rowEval q s l ↔ rowEval slope (fun _ => 1) l*d = 0 ∧
      ∀ i ∈ l, (s i-price)*(v i-q i) = slope i*d := by
  have bound := attack_score_bound l q v s slope price d mass localBound
  suffices h : (rowEval v s l - rowEval q s l = rowEval slope (fun _ => 1) l*d +
      price*(rowEval v (fun _ => 1) l - rowEval q (fun _ => 1) l)) ↔
      ∀ i ∈ l, (s i-price)*(v i-q i) = slope i*d by
    rw [mass] at h
    grind
  clear bound sign mass
  induction l with
  | nil => simp only [rowEval]; grind
  | cons i l ih =>
    have head := localBound i (by simp)
    have tail := fun j (hj : j ∈ l) => localBound j (by simp [hj])
    have bound := priced_bound l q v s slope price d tail
    rw [List.forall_mem_cons, ← ih tail]
    simp only [rowEval]
    grind

/-- A common price certifies a maximizer against every feasible competitor.
Each coordinate is frozen, unused, marginal, or at an affine capacity.
At the floor only the sign of the total slope matters. -/
theorem attack_price_optimal (l : List I) (q v s slope : I → F) (price d : F)
    (mass : rowEval q (fun _ => 1) l = rowEval v (fun _ => 1) l)
    (sign : d = 0 ∨ rowEval slope (fun _ => 1) l = 0 ∨
      (0 ≤ d ∧ rowEval slope (fun _ => 1) l ≤ 0))
    (cert : ∀ i ∈ l,
      (slope i = 0 ∧ (v i = q i ∨ s i = price ∨ (s i ≤ price ∧ q i ≤ v i))) ∨
      (∃ r, slope i = (s i-price)*r ∧ v i ≤ q i + r*d ∧
        (price ≤ s i ∨ v i = q i + r*d))) :
    rowEval v s l ≤ rowEval q s l := by
  have localBound (i) (hi : i ∈ l) : (s i-price)*(v i-q i) ≤ slope i*d := by
    rcases cert i hi with ⟨hz,h⟩ | ⟨r,eq,cap,active⟩
    · rcases h with h | h | ⟨hs,hv⟩
      · rw [hz,h]; grind
      · rw [hz,h]; grind
      · rw [hz]
        have := OrderedRing.mul_nonneg (show 0 ≤ price-s i by grind)
          (show 0 ≤ v i-q i by grind)
        grind
    · rw [eq]
      exact filled_score _ _ _ _ _ cap (by grind)
  have bound := attack_score_bound l q v s slope price d mass localBound
  rcases sign with h | h | ⟨hd,hs⟩
  · rw [h] at bound; grind
  · rw [h] at bound; grind
  · have := OrderedRing.mul_nonneg
      (show 0 ≤ -rowEval slope (fun _ => 1) l by grind) hd
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- A feasible point can be extended away from a competitor precisely
when every affine inequality tight here is also tight there. The two
vectors record the slacks at the point and the competitor respectively. -/
theorem slack_extension_iff (l : List I) (s v : I → F)
    (hs : ∀ i ∈ l, 0 ≤ s i) (hv : ∀ i ∈ l, 0 ≤ v i) :
    (∃ e : F, 0 < e ∧ ∀ i ∈ l, 0 ≤ s i + e*(s i-v i)) ↔
      ∀ i ∈ l, s i = 0 → v i = 0 := by
  constructor
  · rintro ⟨e,he,h⟩ i hi hz
    specialize h i hi
    rw [hz] at h
    specialize hv i hi
    by_cases z : v i = 0
    · exact z
    have := OrderedRing.mul_pos he (show 0 < v i by grind)
    grind
  intro tight
  induction l with
  | nil => exact ⟨1, by grind, by simp⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hs hv tight
    obtain ⟨e,he,h⟩ := ih hs.2 hv.2 tight.2
    by_cases ok : 0 ≤ s i + e*(s i-v i)
    · exact ⟨e,he,List.forall_mem_cons.mpr ⟨ok,h⟩⟩
    have si : 0 < s i := by
      by_cases z : s i = 0
      · have := tight.1 z; grind
      grind
    have diff : 0 < v i - s i := by
      by_cases k : 0 ≤ s i-v i
      · have := OrderedRing.mul_nonneg (show 0 ≤ e by grind) k
        grind
      grind
    let r := (v i-s i)⁻¹ * s i
    have eq : r*(v i-s i) = s i := by
      have := Field.inv_mul_cancel (show v i-s i ≠ 0 by grind)
      unfold r
      grind
    have hr : 0 < r := by
      by_cases k : 0 ≤ -r
      · have := OrderedRing.mul_nonneg k (show 0 ≤ v i-s i by grind)
        grind
      grind
    have le : r ≤ e := by
      by_cases k : 0 ≤ r-e
      · have := OrderedRing.mul_nonneg k (show 0 ≤ v i-s i by grind)
        grind
      grind
    refine ⟨r,hr,List.forall_mem_cons.mpr ⟨by grind,?_⟩⟩
    intro j hj
    specialize h j hj
    have := hs.2 j hj
    by_cases k : 0 ≤ s j-v j
    · have := OrderedRing.mul_nonneg (show 0 ≤ r by grind) k
      grind
    have := OrderedRing.mul_nonneg (show 0 ≤ e-r by grind)
      (show 0 ≤ v j-s j by grind)
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Maximum group mass when the two ceilings have opposite slopes.
The parameters u and v are the ceilings at the left endpoint.
An interior optimum can be chosen where both ceilings bind. -/
theorem group_peak (u v a b d : F) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ∃ t : F, 0 ≤ t ∧ t ≤ d ∧
      (t = 0 ∨ t = d ∨ u+a*t = v-b*t) ∧
      ∀ x y : F, 0 ≤ x → x ≤ d → y ≤ u+a*x → y ≤ v-b*x →
        y ≤ u+a*t ∧ y ≤ v-b*t := by
  by_cases left : v ≤ u
  · refine ⟨0, by grind, hd, .inl rfl, ?_⟩
    intro x y hx _ _ h
    have := OrderedRing.mul_nonneg hb hx
    grind
  by_cases right : u+a*d ≤ v-b*d
  · refine ⟨d, hd, by grind, .inr (.inl rfl), ?_⟩
    intro x y _ hx h _
    have := OrderedRing.mul_nonneg ha (show 0 ≤ d-x by grind)
    grind
  let t := (a+b)⁻¹ * (v-u)
  have eq : (a+b)*t = v-u := by
    have nz : a+b ≠ 0 := by
      intro h
      have : (a+b)*d = 0 := by rw [h]; grind
      grind
    have := Field.inv_mul_cancel nz
    unfold t
    grind
  have pos : 0 ≤ a+b := by grind
  have lo : 0 ≤ t := by
    by_cases h : 0 ≤ -t
    · have := OrderedRing.mul_nonneg pos h
      grind
    grind
  have hi : t ≤ d := by
    by_cases h : 0 ≤ t-d
    · have := OrderedRing.mul_nonneg pos h
      grind
    grind
  refine ⟨t, lo, hi, .inr (.inr (by grind)), ?_⟩
  intro x y _ _ hu hv
  by_cases h : 0 ≤ t-x
  · have := OrderedRing.mul_nonneg ha h
    grind
  have := OrderedRing.mul_nonneg hb (show 0 ≤ x-t by grind)
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- For forced masses f,g and residual capacities r,s inside and outside
a group, the feasible group totals form exactly the indicated interval. -/
theorem group_split (f g r s y : F) :
    (∃ i j : F, 0 ≤ i ∧ i ≤ r ∧ 0 ≤ j ∧ j ≤ s ∧
      f+g+i+j = 1 ∧ y = f+i) ↔
    f ≤ y ∧ 1-g-s ≤ y ∧ y ≤ f+r ∧ y ≤ 1-g := by
  constructor
  · rintro ⟨i,j,hi,hr,hj,hs,mass,eq⟩
    grind
  intro h
  exact ⟨y-f,1-g-y,by grind⟩

/-- Filling preferred slots first realizes one of the two upper ceilings. -/
theorem group_fill (f g r s : F) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (lo : f+g ≤ 1) (hi : 1 ≤ f+g+r+s) :
    ∃ i j : F, 0 ≤ i ∧ i ≤ r ∧ 0 ≤ j ∧ j ≤ s ∧
      f+g+i+j = 1 ∧ (f+i = f+r ∨ f+i = 1-g) := by
  by_cases h : f+r ≤ 1-g
  · exact ⟨r,1-f-g-r,by grind⟩
  exact ⟨1-f-g,0,by grind⟩

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Gluing independent pool witnesses preserves both prescribed totals. -/
theorem pool_totals_iff (l r : List I) (lo hi : I → F) (y z : F)
    (nd : (l ++ r).Nodup) (bounds : ∀ i ∈ l ++ r, lo i ≤ hi i) :
    (∃ q : I → F, rowEval q (fun _ => 1) l = y ∧
      rowEval q (fun _ => 1) r = z ∧ ∀ i ∈ l ++ r, lo i ≤ q i ∧ q i ≤ hi i) ↔
    (rowEval lo (fun _ => 1) l ≤ y ∧ y ≤ rowEval hi (fun _ => 1) l) ∧
    (rowEval lo (fun _ => 1) r ≤ z ∧ z ≤ rowEval hi (fun _ => 1) r) := by
  classical
  obtain ⟨left,right,disj⟩ := List.nodup_append.mp nd
  rw [← box_mass_iff l lo hi y left (by grind),
      ← box_mass_iff r lo hi z right (by grind)]
  constructor
  · rintro ⟨q,h,k,b⟩
    exact ⟨⟨q,h,by grind⟩,⟨q,k,by grind⟩⟩
  rintro ⟨⟨u,hu,bu⟩,⟨v,hv,bv⟩⟩
  let q := fun i => if i ∈ l then u i else v i
  have agree (s : List I) (w : I → F) (h : ∀ i ∈ s, q i = w i) :
      rowEval q (fun _ => 1) s = rowEval w (fun _ => 1) s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [rowEval, rowEval, h i (by simp), ih (by grind)]
  refine ⟨q,(agree l u (by intro i h; simp [q,h])).trans hu,?_,?_⟩
  · apply Eq.trans _ hv
    apply agree
    intro i hi
    have hn : i ∉ l := fun h => disj i h i hi rfl
    simp [q,hn]
  · intro i hi
    unfold q
    split <;> grind

/-- Eliminate the common level from lower and upper cuts. Each lower
cut must lie below every upper cut, including cuts from other pools. -/
theorem common_level_iff (l : List I) (low high : I → F) (a b : F) :
    (∃ c : F, a ≤ c ∧ c ≤ b ∧ ∀ i ∈ l, low i ≤ c ∧ c ≤ high i) ↔
    a ≤ b ∧ (∀ i ∈ l, low i ≤ b ∧ a ≤ high i) ∧
      ∀ i ∈ l, ∀ j ∈ l, low i ≤ high j := by
  constructor
  · rintro ⟨c,ha,hb,h⟩
    exact ⟨by grind, fun i hi => by have := h i hi; grind,
      fun i hi j hj => by have := h i hi; have := h j hj; grind⟩
  classical
  rintro ⟨ab,outer,cross⟩
  induction l generalizing a with
  | nil => exact ⟨a,by grind⟩
  | cons i l ih =>
    let p := if a ≤ low i then low i else a
    have hp : a ≤ p ∧ low i ≤ p ∧ p ≤ b ∧ p ≤ high i := by
      unfold p
      split <;> grind
    obtain ⟨c,hc,hb,h⟩ := ih p hp.2.2.1 (by unfold p; split <;> grind) (by grind)
    by_cases ok : c ≤ high i
    · exact ⟨c,by grind⟩
    exact ⟨high i,by grind⟩

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I J : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Independent box tests suffice for a single allocation on every pool. -/
theorem partition_totals_iff (gs : List I) (slots : I → List J)
    (lo hi : J → F) (y : I → F)
    (nd : (gs.flatMap slots).Nodup)
    (bounds : ∀ i ∈ gs.flatMap slots, lo i ≤ hi i) :
    (∃ q : J → F, (∀ g ∈ gs, rowEval q (fun _ => 1) (slots g) = y g) ∧
      ∀ i ∈ gs.flatMap slots, lo i ≤ q i ∧ q i ≤ hi i) ↔
    ∀ g ∈ gs, rowEval lo (fun _ => 1) (slots g) ≤ y g ∧
      y g ≤ rowEval hi (fun _ => 1) (slots g) := by
  classical
  induction gs with
  | nil => exact ⟨by simp, fun _ => ⟨lo,by simp⟩⟩
  | cons g gs ih =>
    rw [List.flatMap_cons] at nd bounds ⊢
    obtain ⟨left,right,disj⟩ := List.nodup_append.mp nd
    have head := box_mass_iff (slots g) lo hi (y g) left
      (fun i h => bounds i (List.mem_append_left _ h))
    have tail := ih right (fun i h => bounds i (List.mem_append_right _ h))
    simp only [List.forall_mem_cons]
    rw [← head, ← tail]
    constructor
    · rintro ⟨q,⟨h,k⟩,b⟩
      exact ⟨⟨q,h,fun i m => b i (List.mem_append_left _ m)⟩,
        ⟨q,k,fun i m => b i (List.mem_append_right _ m)⟩⟩
    rintro ⟨⟨u,hu,bu⟩,⟨v,hv,bv⟩⟩
    let q := fun i => if i ∈ slots g then u i else v i
    have agree (s : List J) (w : J → F) (h : ∀ i ∈ s, q i = w i) :
        rowEval q (fun _ => 1) s = rowEval w (fun _ => 1) s := by
      induction s with
      | nil => rfl
      | cons i s ih =>
        rw [rowEval, rowEval, h i (by simp), ih (by grind)]
    refine ⟨q,⟨(agree _ u (by intro i h; simp [q,h])).trans hu,?_⟩,?_⟩
    · intro k hk
      refine (agree _ v ?_).trans (hv k hk)
      intro i m
      have hm : i ∈ gs.flatMap slots := List.mem_flatMap.mpr ⟨k,hk,m⟩
      have hn : i ∉ slots g := fun h => disj i h i hm rfl
      simp [q,hn]
    · intro i m
      unfold q
      split <;> grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- The steeper line dominates exactly to the right of the crossing. -/
theorem line_crossing_iff (a b c d t x : F) (steeper : b < d)
    (cross : a+b*t = c+d*t) :
    a+b*x ≤ c+d*x ↔ t ≤ x := by
  have pos : 0 < d-b := by grind
  constructor
  · intro h
    by_cases k : x < t
    · have := OrderedRing.mul_pos pos (show 0 < t-x by grind)
      grind
    grind
  intro h
  have := OrderedRing.mul_nonneg (show 0 ≤ d-b by grind) (show 0 ≤ x-t by grind)
  grind

/-- A reversed pair of breakpoints makes the middle constraint redundant,
including at a triple tie. Negating lines and level handles upper cuts. -/
theorem discard_middle_iff (a b c d e f s t x y : F)
    (left : b < d) (right : d < f)
    (first : a+b*s = c+d*s) (second : c+d*t = e+f*t) (rev : t ≤ s) :
    (a+b*x ≤ y ∧ c+d*x ≤ y ∧ e+f*x ≤ y) ↔
    (a+b*x ≤ y ∧ e+f*x ≤ y) := by
  have h := line_crossing_iff a b c d s x left first
  have k := line_crossing_iff c d e f t x right second
  grind

/-- Endpoint tests certify the entire interval of a fixed pair of cuts. -/
theorem affine_cell_iff (a b c d l r : F) (order : l ≤ r) :
    (∀ x : F, l ≤ x → x ≤ r → a+b*x ≤ c+d*x) ↔
    a+b*l ≤ c+d*l ∧ a+b*r ≤ c+d*r := by
  constructor
  · intro h
    exact ⟨h l (by grind) order, h r order (by grind)⟩
  intro h x hl hr
  by_cases k : b ≤ d
  · have := OrderedRing.mul_nonneg (show 0 ≤ d-b by grind) (show 0 ≤ x-l by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ b-d by grind) (show 0 ≤ r-x by grind)
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I J : Type} [LE F] [IsLinearOrder F]

/-- The sweep may retain extra pairs at simultaneous events. It suffices
to include one extremizing pair at each parameter. -/
theorem swept_level_iff (lower : I → F → F) (upper : J → F → F)
    (keep : I → J → Prop) (x : F)
    (covers : ∃ i j, keep i j ∧ (∀ k, lower k x ≤ lower i x) ∧
      (∀ k, upper j x ≤ upper k x)) :
    (∃ y, (∀ i, lower i x ≤ y) ∧ (∀ j, y ≤ upper j x)) ↔
    ∀ i j, keep i j → lower i x ≤ upper j x := by
  constructor
  · rintro ⟨y,h,k⟩ i j _
    have := h i
    have := k j
    grind
  intro h
  obtain ⟨i,j,p,l,u⟩ := covers
  refine ⟨lower i x,l,?_⟩
  intro k
  have := h i j p
  have := u k
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- A tight cut for each available direction certifies a global maximum
of the minimum slack. At a boundary only the inward cut is needed. -/
theorem margin_optimal (a b : I → F) (t v : F)
    (ht : 0 ≤ t ∧ t ≤ 1)
    (feas : ∀ i, v ≤ a i + b i*t)
    (left : t = 0 ∨ ∃ i, 0 ≤ b i ∧ a i + b i*t = v)
    (right : t = 1 ∨ ∃ i, b i ≤ 0 ∧ a i + b i*t = v) :
    (∃ x : F, 0 ≤ x ∧ x ≤ 1 ∧ ∀ i, v ≤ a i + b i*x) ∧
    ∀ x w : F, 0 ≤ x → x ≤ 1 → (∀ i, w ≤ a i + b i*x) → w ≤ v := by
  refine ⟨⟨t, ht.1, ht.2, feas⟩, ?_⟩
  intro x w hx hy h
  by_cases k : x ≤ t
  · rcases left with e | ⟨i,hi,eq⟩
    · rcases right with f | ⟨i,hi,eq⟩
      · grind
      have := h i
      grind
    have := h i
    have := OrderedRing.mul_nonneg hi (show 0 ≤ t-x by grind)
    grind
  rcases right with e | ⟨i,hi,eq⟩
  · grind
  have := h i
  have := OrderedRing.mul_nonneg (show 0 ≤ -b i by grind) (show 0 ≤ x-t by grind)
  grind

/-- Eliminate the parameter from two opposing cuts. The scaled
combination is constant, so a negative numerator excludes every x. -/
theorem opposing_cuts (a b c d x w : F) (hb : 0 ≤ b) (hd : d ≤ 0)
    (h : w ≤ a+b*x) (k : w ≤ c+d*x) :
    (b-d)*w ≤ b*c-d*a := by
  have := OrderedRing.mul_nonneg hb (show 0 ≤ c+d*x-w by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ -d by grind) (show 0 ≤ a+b*x-w by grind)
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I J : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- If a superlevel set is represented by lower and upper bounds,
the same extremal pairs test containment of a translated closed window. -/
theorem swept_window_iff (lower : I → F → F) (upper : J → F → F)
    (keep : I → J → Prop) (v h : F) (hh : 0 ≤ h)
    (ok : F → Prop)
    (repr : ∀ t, ok t ↔ (∀ i, lower i v ≤ t) ∧ (∀ j, t ≤ upper j v))
    (covers : ∃ i j, keep i j ∧ (∀ k, lower k v ≤ lower i v) ∧
      (∀ k, upper j v ≤ upper k v)) :
    (∃ x, ∀ t, x ≤ t → t ≤ x+h → ok t) ↔
    ∀ i j, keep i j → h ≤ upper j v - lower i v := by
  constructor
  · rintro ⟨x,hx⟩ i j _
    have lo := ((repr x).mp (hx x (by grind) (by grind))).1 i
    have hi := ((repr (x+h)).mp (hx (x+h) (by grind) (by grind))).2 j
    grind
  intro cuts
  obtain ⟨i,j,k,l,u⟩ := covers
  refine ⟨lower i v, ?_⟩
  intro t ht ht'
  apply (repr t).mpr
  constructor
  · intro r
    have := l r
    grind
  intro r
  have := cuts i j k
  have := u r
  grind

/-- Invert a decreasing width bound using a positive reciprocal.
The zero rate domain bound is handled separately. -/
theorem width_inverse_iff (a r s h v : F) (hr : 0 < r) (hs : 0 < s)
    (inv : r*s = 1) :
    h ≤ a-r*v ↔ v ≤ s*a-s*h := by
  have hv : s*(r*v) = v := by grind
  have ha : r*(s*a) = a := by grind
  have hh : r*(s*h) = h := by grind
  constructor
  · intro e
    have := OrderedRing.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ a-r*v-h by grind)
    grind
  intro e
  have := OrderedRing.mul_nonneg (show 0 ≤ r by grind) (show 0 ≤ s*a-s*h-v by grind)
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Rows encode both domain walls and the worse endpoint of each cut. -/
def windowRows (a b c k : I → F) (x h v : F) : Prop :=
  ∀ i, k i * v ≤ a i + b i * x + c i * h

/-- A common supporting row combination and two feasible triples certify
every interpolated triple, even against competitors with unrelated starts. -/
theorem window_segment_optimal (a b c k : I → F)
    (x y l r u v t A C K : F) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (left : windowRows a b c k x l u) (right : windowRows a b c k y r v)
    (pos : 0 < K)
    (dual : ∀ z h w, windowRows a b c k z h w → K*w ≤ A+C*h)
    (tightL : K*u = A+C*l) (tightR : K*v = A+C*r) :
    windowRows a b c k ((1-t)*x+t*y) ((1-t)*l+t*r) ((1-t)*u+t*v) ∧
    ∀ z w, windowRows a b c k z ((1-t)*l+t*r) w → w ≤ (1-t)*u+t*v := by
  constructor
  · intro i
    have hl := left i
    have hr := right i
    have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind)
      (show 0 ≤ a i + b i*x + c i*l - k i*u by grind)
    have := OrderedRing.mul_nonneg ht (show 0 ≤ a i + b i*y + c i*r - k i*v by grind)
    grind
  intro z w hw
  have bound := dual z _ w hw
  have eq : K*((1-t)*u+t*v) = A+C*((1-t)*l+t*r) := by
    have := congrArg (fun s => t*s) tightL
    have := congrArg (fun s => t*s) tightR
    grind
  by_cases good : w ≤ (1-t)*u+t*v
  · exact good
  have := OrderedRing.mul_pos pos (show 0 < w-((1-t)*u+t*v) by grind)
  grind

/-- Eliminate the start without division, allowing either row to be a wall. -/
theorem window_pair_bound (a b c k : I → F) (i j : I)
    (hi : 0 ≤ b i) (hj : b j ≤ 0) (x h v : F)
    (ok : windowRows a b c k x h v) :
    (b i*k j-b j*k i)*v ≤ b i*a j-b j*a i+(b i*c j-b j*c i)*h := by
  have li := ok i
  have lj := ok j
  have := OrderedRing.mul_nonneg hi (show 0 ≤ a j+b j*x+c j*h-k j*v by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ -b j by grind)
    (show 0 ≤ a i+b i*x+c i*h-k i*v by grind)
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- The full start interval at a height with known closed superlevel set. -/
theorem window_starts_iff (ok : F → Prop) (l r x h : F) (hh : 0 ≤ h)
    (span : ∀ t, ok t ↔ l ≤ t ∧ t ≤ r) :
    (∀ t, x ≤ t → t ≤ x+h → ok t) ↔ l ≤ x ∧ x ≤ r-h := by
  constructor
  · intro f
    have := (span x).mp (f x (by grind) (by grind))
    have := (span (x+h)).mp (f (x+h) (by grind) (by grind))
    grind
  intro bounds t ht hu
  exact (span t).mpr (by grind)

/-- Opposing active rows bound displacement at any loss, including
when one row is a wall. At zero loss the start is unique. -/
theorem window_localization (a b c k : I → F) (i j : I)
    (hi : 0 < b i) (hj : b j < 0) (x y h v w : F)
    (left : k i*v = a i + b i*x + c i*h)
    (right : k j*v = a j + b j*x + c j*h)
    (other : windowRows a b c k y h w) :
    b i*(x-y) ≤ k i*(v-w) ∧ (-b j)*(y-x) ≤ k j*(v-w) ∧
      (w = v → y = x) := by
  have := other i
  have := other j
  refine ⟨by grind, by grind, ?_⟩
  intro eq
  by_cases lt : y < x
  · have := OrderedRing.mul_pos hi (show 0 < x-y by grind)
    grind
  by_cases gt : x < y
  · have := OrderedRing.mul_pos (show 0 < -b j by grind) (show 0 < y-x by grind)
    grind
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F I J : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Signed excess over the adaptive frontier at a fixed anchor. -/
def anchorExcess (a b c h v t : F) : F :=
  a + b*((1-h)*t) + c*h - v

/-- Any lower bound on the knot excesses holds on the entire frontier.
The cover hypothesis describes linear interpolation between knots. -/
theorem anchor_knots_iff (a b c : I → F) (h : J → F) (V : F → F)
    (domain : F → Prop) (inside : ∀ j, domain (h j))
    (cover : ∀ z, domain z → ∃ i j : J, ∃ s : F, 0 ≤ s ∧ s ≤ 1 ∧
      z = (1-s)*h i+s*h j ∧ V z = (1-s)*V (h i)+s*V (h j))
    (t w : F) :
    (∀ z, domain z → ∀ i, w ≤ anchorExcess (a i) (b i) (c i) z (V z) t) ↔
    ∀ p : I × J, w ≤ (a p.1+c p.1*h p.2-V (h p.2)) + (b p.1*(1-h p.2))*t := by
  constructor
  · intro all p
    have := all _ (inside p.2) p.1
    unfold anchorExcess at this
    grind
  intro knots z hz i
  obtain ⟨l,r,s,hs,hu,eq,ev⟩ := cover z hz
  have hl : w ≤ a i+c i*h l-V (h l)+b i*(1-h l)*t := knots (i,l)
  have hr : w ≤ a i+c i*h r-V (h r)+b i*(1-h r)*t := knots (i,r)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-s by grind)
    (show 0 ≤ a i+c i*h l-V (h l)+b i*(1-h l)*t-w by grind)
  have := OrderedRing.mul_nonneg hs
    (show 0 ≤ a i+c i*h r-V (h r)+b i*(1-h r)*t-w by grind)
  unfold anchorExcess
  rw [ev, eq]
  grind

/-- One or two active knot rows certify the minimax policy over all widths. -/
theorem anchor_optimal (a b c : I → F) (h : J → F) (V : F → F)
    (domain : F → Prop) (inside : ∀ j, domain (h j))
    (cover : ∀ z, domain z → ∃ i j : J, ∃ s : F, 0 ≤ s ∧ s ≤ 1 ∧
      z = (1-s)*h i+s*h j ∧ V z = (1-s)*V (h i)+s*V (h j))
    (t w : F) (ht : 0 ≤ t ∧ t ≤ 1) :
    let A := fun p : I × J => a p.1+c p.1*h p.2-V (h p.2)
    let B := fun p : I × J => b p.1*(1-h p.2)
    let ok := fun x u : F => ∀ z, domain z → ∀ i,
      u ≤ anchorExcess (a i) (b i) (c i) z (V z) x
    (∀ p, w ≤ A p+B p*t) →
    (t = 0 ∨ ∃ p, 0 ≤ B p ∧ A p+B p*t = w) →
    (t = 1 ∨ ∃ p, B p ≤ 0 ∧ A p+B p*t = w) →
    ok t w ∧ ∀ x u : F, 0 ≤ x → x ≤ 1 → ok x u → u ≤ w := by
  intro A B ok feas left right
  have reduce := anchor_knots_iff a b c h V domain inside cover
  refine ⟨(reduce t w).mpr feas, ?_⟩
  intro x u hx hy good
  exact (margin_optimal A B t w ht feas left right).2 x u hx hy ((reduce x u).mp good)

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Sharp uniform bound on the obstruction from two nested windows.
r and s are the unused lengths, x and y the starts. -/
theorem tracking_pair (r s x y C : F) (hs : 0 ≤ s) (hr : s ≤ r) (hu : r ≤ 1)
    (hy : 0 ≤ y) (ys : y ≤ s) (hn : y ≤ x) (he : x-y ≤ r-s)
    (hc : 0 ≤ C) (disc : (1-C)*(1-C) ≤ 4*C) :
    s*x-r*y ≤ C*(r+s) ∧ r*y-s*x ≤ C*(r+s) := by
  have quad : s*(1-s) ≤ C*(1+s) := by
    let z := 2*s-(1-C)
    have sq : 0 ≤ z*z := by
      by_cases h : 0 ≤ z
      · exact OrderedRing.mul_nonneg h h
      exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
    unfold z at sq
    grind
  have bound : s*(r-s) ≤ C*(r+s) := by
    by_cases h : C ≤ s
    · have := OrderedRing.mul_nonneg (show 0 ≤ s-C by grind) (show 0 ≤ 1-r by grind)
      grind
    have := OrderedRing.mul_nonneg (show 0 ≤ C-s by grind) (show 0 ≤ r-s by grind)
    have := OrderedRing.mul_nonneg hc hs
    grind
  have d : 0 ≤ r-s := by grind
  have := OrderedRing.mul_nonneg d hy
  have := OrderedRing.mul_nonneg hs (show 0 ≤ r-s-(x-y) by grind)
  have := OrderedRing.mul_nonneg d (show 0 ≤ s-y by grind)
  have := OrderedRing.mul_nonneg hs (show 0 ≤ x-y by grind)
  grind

/-- A tight lower constraint at a positive unused length converts
pairwise compatibility into a common tracking anchor. -/
theorem tracking_pivot (r x t C : F) (hr : 0 < r) (tight : r*t = x-C)
    (s y : F) (hi : s*x-r*y ≤ C*(r+s)) :
    s*t ≤ y+C := by
  have eq : r*(s*t) = s*(x-C) := by rw [← tight]; grind

  by_cases k : s*t ≤ y+C
  · exact k
  have := OrderedRing.mul_pos hr (show 0 < s*t-(y+C) by grind)
  grind

theorem tracking_margin (a b x u v L C : F) (feas : v ≤ a+b*x)
    (hb : -L ≤ b ∧ b ≤ L) (err : x-C ≤ u ∧ u ≤ x+C) :
    v-L*C ≤ a+b*u := by
  by_cases h : 0 ≤ b
  · have := OrderedRing.mul_nonneg h (show 0 ≤ u-x+C by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ L-b by grind) (show 0 ≤ C by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ x+C-u by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ L+b by grind) (show 0 ≤ C by grind)
  grind



/-- Finite interval intersection for the tracking constraints. Each lower
endpoint is supplied by its defining equation to avoid division at r=0. -/
theorem tracking_exists {I : Type} (r x l : I → F) (C : F) (hc : 0 ≤ C)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ r i)
    (lower : ∀ i, x i-C ≤ r i*l i ∧ l i ≤ 1 ∧
      (l i = 0 ∨ (0 < r i ∧ r i*l i = x i-C)))
    (pair : ∀ i j, r j*x i-r i*x j ≤ C*(r i+r j)) (rows : List I) :
    ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i ∈ rows, x i-C ≤ r i*t ∧ r i*t ≤ x i+C := by
  suffices ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ (∀ i ∈ rows, l i ≤ t) ∧
      ∀ j, r j*t ≤ x j+C by
    obtain ⟨t,ht,hu,h,up⟩ := this
    refine ⟨t,ht,hu,?_⟩
    intro i hi
    have le := h i hi
    have := box i
    have := (lower i).1
    have := OrderedRing.mul_nonneg (show 0 ≤ r i by grind) (show 0 ≤ t-l i by grind)
    exact ⟨by grind,up i⟩
  induction rows with
  | nil =>
    refine ⟨0,by grind,by grind,by simp,?_⟩
    intro j
    have := box j
    grind
  | cons i rows ih =>
    obtain ⟨t,ht,hu,h,up⟩ := ih
    by_cases le : l i ≤ t
    · exact ⟨t,ht,hu,by grind,up⟩
    obtain ⟨_,u,d⟩ := lower i
    obtain ⟨pos,eq⟩ := d.resolve_left (by grind)
    refine ⟨l i,by grind,u,by grind,?_⟩
    intro j
    exact tracking_pivot _ _ _ _ pos eq _ _ (pair i j)
end Goodman.MomentGap


namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Normalize the rising slope to one. The falling cut is c+b(r-x)
at unused length r. The two heights need only be feasible. -/
theorem anchor_pair_bound (a b c s r y x u v : F)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hr : s ≤ r) (hy : y ≤ s)
    (ul : u ≤ a+y) (ur : u ≤ c+b*(s-y))
    (vl : v ≤ a+x) (vr : v ≤ c+b*(r-x)) :
    (1+b)*(b*r*(u-a)+s*(v-c-b*r)) ≤ b*s*(r-s) := by
  have mul := fun {m n : F} (hm : 0 ≤ m) (hn : 0 ≤ n) =>
    OrderedRing.mul_nonneg hm hn
  have d : 0 ≤ r-s := by grind
  have bs := mul hb hs
  have br := mul hb (show 0 ≤ r by grind)
  have k : 0 ≤ b*(r-s)+b*(b*r) := by
    have := mul hb d
    have := mul hb br
    grind
  have h₁ := mul k (show 0 ≤ a+y-u by grind)
  have h₂ := mul bs (show 0 ≤ c+b*(s-y)-u by grind)
  have h₃ := mul bs (show 0 ≤ a+x-v by grind)
  have h₄ := mul hs (show 0 ≤ c+b*(r-x)-v by grind)
  have h₅ := mul (mul (mul hb (show 0 ≤ 1+b by grind)) d) (show 0 ≤ s-y by grind)
  grind

private theorem square_nn (z : F) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact OrderedRing.mul_nonneg h h
  exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

/-- q = z² is the ratio of unused lengths. g is the positive
solution of g²+g=1. Equality occurs at b=z=g. -/
theorem anchor_uniform_bound (b z g : F) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hg : 1 ≤ 2*g) (gold : g*g+g = 1) :
    b*z^2*(1-z^2) ≤ (1+b)*(b+z^2)*g^5 := by
  have poly : z^2*(1-z) ≤ (1+z)*g^5 := by
    have e : g^5 = 5*g-3 := by grind
    rw [e]
    have id : (z-g)*(z-g)*(z+2*g-1) = (1+z)*(5*g-3)-z^2*(1-z) := by grind
    have := OrderedRing.mul_nonneg (square_nn (z-g)) (show 0 ≤ z+2*g-1 by grind)
    grind
  have pos : 0 ≤ g := by grind
  have gg := OrderedRing.mul_nonneg pos pos
  have p : 0 ≤ g^5 := by
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg gg gg) pos
    grind
  have := OrderedRing.mul_nonneg (square_nn (b-z)) p
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb (show 0 ≤ 1+z by grind))
    (show 0 ≤ (1+z)*g^5-z^2*(1-z) by grind)
  grind

/-- For cuts x and q+b(r-x), a single anchor covers every feasible
height up to loss E. The two equations encode ties at r=q and r=1. -/
theorem tent_anchor (q b t E r x v : F)
    (hb : 0 ≤ b) (hr : r ≤ 1) (hx : x ≤ r)
    (hl : v ≤ x) (hu : v ≤ q+b*(r-x))
    (ht : t ≤ 1) (speed : b ≤ (1+b)*t)
    (small : E = q*(1-t))
    (large : (1+b)*(E+q+b*(1-t)) = q+b) :
    v-E ≤ r*t ∧ v-E ≤ q+b*(r-r*t) := by
  have := OrderedRing.mul_nonneg hb (show 0 ≤ x-v by grind)
  have rate : 0 ≤ (1+b)*t-b := by grind
  constructor
  · by_cases h : r ≤ q
    · have := OrderedRing.mul_nonneg (show 0 ≤ q-r by grind) (show 0 ≤ 1-t by grind)
      grind
    have := OrderedRing.mul_nonneg rate (show 0 ≤ r-q by grind)
    by_cases bad : r*t < v-E
    · have := OrderedRing.mul_nonneg hb (show 0 ≤ v-E-r*t by grind)
      have := congrArg (fun z => b*z) small
      grind
    grind
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb rate) (show 0 ≤ 1-r by grind)
  by_cases bad : q+b*(r-r*t) < v-E
  · have := OrderedRing.mul_nonneg hb (show 0 ≤ v-E-(q+b*(r-r*t)) by grind)
    grind
  grind

/-- The same two ties force every competing anchor with no greater
loss to coincide with t and pay E. -/
theorem tent_unique (q b t E u D : F) (hq : 0 < q) (hb : 0 < b)
    (le : D ≤ E) (small : q*(1-u) ≤ D) (tight : q*(1-t) = E)
    (large : E+b*(u-t) ≤ D) : u = t ∧ D = E := by
  by_cases h : u < t
  · have := OrderedRing.mul_pos hq (show 0 < t-u by grind)
    grind
  by_cases k : t < u
  · have := OrderedRing.mul_pos hb (show 0 < u-t by grind)
    grind
  grind

/-- Exact fixed-slope deficit in terms of length and feasibility slacks. -/
theorem anchor_slope_deficit (a b c s r y x u v k : F)
    (root : k*k+2*b*k = b) :
    r*(b*r+s)*k^2 - (1+b)*(b*r*(u-a)+s*(v-c-b*r)) =
      b*(s-k*r)^2 +
      b*((1+b)*r-s)*(a+y-u) + b*s*(c+b*(s-y)-u) +
      b*(1+b)*(r-s)*(s-y) + s*(b*(a+x-v)+(c+b*(r-x)-v)) := by
  have := congrArg (fun t => r*s*t) root
  grind

/-- Retain the quadratic length penalty even at degenerate windows. -/
theorem anchor_slope_bound (a b c s r y x u v k : F)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hr : s ≤ r) (hy : y ≤ s)
    (ul : u ≤ a+y) (ur : u ≤ c+b*(s-y))
    (vl : v ≤ a+x) (vr : v ≤ c+b*(r-x))
    (root : k*k+2*b*k = b) :
    (1+b)*(b*r*(u-a)+s*(v-c-b*r)) + b*(s-k*r)^2 ≤ r*(b*r+s)*k^2 := by
  have := anchor_pair_bound a b c s r y x u v hb hs hr hy ul ur vl vr
  have := congrArg (fun t => r*s*t) root
  grind

/-- Equality in the length optimization singles out one ratio. -/
theorem anchor_slope_tight (b s r k : F) (hb : 0 < b)
    (root : k*k+2*b*k = b) :
    b*s*(r-s) = r*(b*r+s)*k^2 ↔ s = k*r := by
  have := congrArg (fun t => r*s*t) root
  have id : r*(b*r+s)*k^2 - b*s*(r-s) = b*(s-k*r)*(s-k*r) := by grind
  constructor
  · intro h
    have zero : b*(s-k*r)*(s-k*r) = 0 := by grind
    grind
  · intro h
    rw [h] at id ⊢
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Keep the wall offset q after normalizing the rising cut to x.
The two branches intersect at s = q. -/
theorem anchor_offset_branches (b q s r y x u v N : F)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hr : s ≤ r) (hy : y ≤ s)
    (ul : u ≤ y) (ur : u ≤ q+b*(s-y))
    (vl : v ≤ x) (vr : v ≤ q+b*(r-x))
    (num : N = (1+b)*(b*r*u+s*(v-q-b*r))) :
    N ≤ b*s*(r-q) ∧ N ≤ b*q*(r-s) := by
  have br := OrderedRing.mul_nonneg hb (show 0 ≤ r by grind)
  have long := OrderedRing.mul_nonneg hs (show 0 ≤ q+b*r-(1+b)*v by
    have := OrderedRing.mul_nonneg hb (show 0 ≤ x-v by grind)
    grind)
  constructor
  · have := OrderedRing.mul_nonneg br (show 0 ≤ (1+b)*(s-u) from
      OrderedRing.mul_nonneg (by grind) (by grind))
    grind
  · have short : 0 ≤ q+b*s-(1+b)*u := by
      have := OrderedRing.mul_nonneg hb (show 0 ≤ y-u by grind)
      grind
    have := OrderedRing.mul_nonneg br short
    grind

/-- At fixed long length r and interior offset q, the exact loss cap
is attained only at the kink s = q. -/
theorem anchor_offset_peak (b q s r N : F)
    (hb : 0 < b) (hq : 0 < q) (hr : q < r)
    (left : N ≤ b*s*(r-q)) (right : N ≤ b*q*(r-s)) :
    (b*r+q)*N ≤ (b*r+s)*b*q*(r-q) ∧
    ((b*r+q)*N = (b*r+s)*b*q*(r-q) → s = q) := by
  have br := OrderedRing.mul_pos hb (show 0 < r by grind)
  have w : 0 < b*r+q := by grind
  have L := OrderedRing.mul_nonneg (show 0 ≤ b*r+q by grind)
    (show 0 ≤ b*s*(r-q)-N by grind)
  have R := OrderedRing.mul_nonneg (show 0 ≤ b*r+q by grind)
    (show 0 ≤ b*q*(r-s)-N by grind)
  by_cases h : s < q
  · have := OrderedRing.mul_pos (OrderedRing.mul_pos br hb)
      (OrderedRing.mul_pos (show 0 < r-q by grind) (show 0 < q-s by grind))
    grind
  by_cases k : q < s
  · have := OrderedRing.mul_pos (OrderedRing.mul_pos hb hq)
      (OrderedRing.mul_pos (show 0 < b*r+r by grind) (show 0 < s-q by grind))
    grind
  have eq : s = q := by grind
  subst s
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Strict growth of the peak factor (r-q)/(br+q), after clearing
denominators. This also measures the cost of shortening the long window. -/
theorem anchor_offset_growth (b q r R : F)
    (hb : 0 ≤ b) (hq : 0 < q) (hr : r < R) :
    (r-q)*(b*R+q) < (R-q)*(b*r+q) := by
  have := OrderedRing.mul_pos hq (OrderedRing.mul_pos
    (show 0 < 1+b by grind) (show 0 < R-r by grind))
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
/-- Beyond the first contact with a ceiling, the obstruction numerator
cannot increase. The identity retains both sources of slack. -/
theorem anchor_ceiling_deficit (b q s r R u v C : F) :
    b*R*u+s*(C-q-b*R) - (b*r*u+s*(v-q-b*r)) =
      b*(r-R)*(s-u)+s*(C-v) := by grind

/-- A positive obstruction past contact forces the shorter length below
contact and persists on replacing the long window by the contact window. -/
theorem anchor_ceiling_reduce (b q s r R u v C : F)
    (hb : 0 < b) (hs : 0 ≤ s) (hR : 0 ≤ R) (hr : R ≤ r)
    (hu : u ≤ s) (uc : u ≤ C) (vc : v ≤ C)
    (cp : 0 ≤ C) (contact : (1+b)*C = q+b*R)
    (pos : 0 < b*r*u+s*(v-q-b*r)) :
    s < R ∧ b*r*u+s*(v-q-b*r) ≤ b*R*u+s*(C-q-b*R) := by
  have h := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ r-R by grind))
    (show 0 ≤ s-u by grind)
  have k := OrderedRing.mul_nonneg hs (show 0 ≤ C-v by grind)
  have cmp : b*r*u+s*(v-q-b*r) ≤ b*R*u+s*(C-q-b*R) := by grind
  refine ⟨?_, cmp⟩
  have bound := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ b by grind) hR) (show 0 ≤ C-u by grind)
  have eq : s*(C-q-b*R) = -(s*b*C) := by
    have := congrArg (fun z => s*z) contact
    grind
  by_cases le : R ≤ s
  · have := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (show 0 ≤ b by grind) cp) (show 0 ≤ s-R by grind)
    grind
  grind

end Goodman.MomentGap
namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

private theorem anchor_product_zero (a b : F) (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ a*b ∧ (a*b = 0 → b = 0) := by
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) hb
  by_cases h : 0 < b
  · have := OrderedRing.mul_pos ha h
    grind
  grind

/-- Direct peak inequality with t = br and w = 1+b. Equality forces
both windows to use the full available height of the pair. -/
theorem anchor_height_rigidity (w t q s u v : F)
    (hw : 1 ≤ w) (ht : 0 < t) (hq : 0 < q) (hv : q < v)
    (hu : u ≤ s) (short : w*u ≤ q+(w-1)*s) (long : w*v ≤ t+q) :
    w*v*(t*u+s*(v-q-t)) ≤ (t+s)*q*(v-q) ∧
    (w*v*(t*u+s*(v-q-t)) = (t+s)*q*(v-q) ↔
      s = q ∧ u = s ∧ w*v = t+q) := by
  have vp : 0 < v := by grind
  have diff : 0 < v-q := by grind
  have vt := OrderedRing.mul_pos vp ht
  have qd := OrderedRing.mul_pos hq diff
  obtain ⟨l, lz⟩ := anchor_product_zero _ _ qd (show 0 ≤ t+q-w*v by grind)
  by_cases h : s ≤ q
  · have := OrderedRing.mul_nonneg (show 0 ≤ w-1 by grind) (show 0 ≤ v by grind)
    obtain ⟨a, az⟩ := anchor_product_zero _ _ (OrderedRing.mul_pos
      (show 0 < w*v-q by grind) diff) (show 0 ≤ q-s by grind)
    obtain ⟨c, cz⟩ := anchor_product_zero _ _ (OrderedRing.mul_pos vt
      (show 0 < w by grind)) (show 0 ≤ s-u by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ t+q-w*v by grind)
    have extra := OrderedRing.mul_nonneg (show 0 ≤ w-1 by grind) (show 0 ≤ v*q from
      OrderedRing.mul_nonneg (by grind) (by grind))
    have a := OrderedRing.mul_pos (show 0 < v*(t+q-w*v)+(w-1)*(v*q)+q*(v-q) by grind)
      (show 0 < s-q by grind)
    have c := OrderedRing.mul_nonneg (show 0 ≤ v*t by grind)
      (show 0 ≤ w*(s-u)-(s-q) by grind)
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Transfer a local height estimate to the global ceiling. D is the
positive denominator t+s and J the obstruction numerator. -/
theorem anchor_height_transfer (w D J q v C : F)
    (hd : 0 < D) (hq : 0 < q) (hv : q < v) (hc : v ≤ C)
    (localBound : w*v*J ≤ D*q*(v-q)) :
    w*C*J ≤ D*q*(C-q) ∧
    (w*C*J = D*q*(C-q) ↔ v = C ∧ w*v*J = D*q*(v-q)) := by
  by_cases h : v = C
  · subst C
    grind
  have strict := OrderedRing.mul_pos (OrderedRing.mul_pos hd hq)
    (OrderedRing.mul_pos hq (show 0 < C-v by grind))
  have scaled := OrderedRing.mul_nonneg (show 0 ≤ C by grind)
    (show 0 ≤ D*q*(v-q)-w*v*J by grind)
  have lt : w*C*J < D*q*(C-q) := by
    by_cases bad : D*q*(C-q) ≤ w*C*J
    · have := OrderedRing.mul_nonneg (show 0 ≤ v by grind)
        (show 0 ≤ w*C*J-D*q*(C-q) by grind)
      grind
    grind
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Consecutive frontier knots switch order at a translated secant slope. -/
theorem anchor_secant_test (a b c h k v w d t : F)
    (hk : h < k) (sec : v-w = d*(k-h)) :
    anchorExcess a b c h v t ≤ anchorExcess a b c k w t ↔ b*t ≤ c+d := by
  have pos : 0 < k-h := by grind
  unfold anchorExcess
  constructor
  · intro le
    by_cases bad : c+d < b*t
    · have := OrderedRing.mul_pos pos (show 0 < b*t-(c+d) by grind)
      grind
    grind
  · intro le
    have := OrderedRing.mul_nonneg (show 0 ≤ k-h by grind)
      (show 0 ≤ c+d-b*t by grind)
    grind

/-- Two retained supports exclude all exterior anchors. A plateau
also needs a horizontal support to preserve its optimal value. -/
theorem anchor_compression {I : Type} (a b : I → F) (l r y : F)
    (hl : ∀ i, y ≤ a i+b i*l) (hr : ∀ i, y ≤ a i+b i*r)
    (left : l = 0 ∨ ∃ i, 0 < b i ∧ a i+b i*l = y)
    (right : r = 1 ∨ ∃ i, b i < 0 ∧ a i+b i*r = y)
    (cap : ∀ x, l ≤ x → x ≤ r → ∃ i, a i+b i*x = y)
    (x z : F) (hx : 0 ≤ x) (hu : x ≤ 1) (hz : y ≤ z) :
    (∀ i, z ≤ a i+b i*x) ↔ z = y ∧ l ≤ x ∧ x ≤ r := by
  constructor
  · intro feasible
    have lo : l ≤ x := by
      rcases left with h | ⟨i, pos, eq⟩
      · grind
      specialize feasible i
      by_cases bad : x < l
      · have := OrderedRing.mul_pos pos (show 0 < l-x by grind)
        grind
      grind
    have hi : x ≤ r := by
      rcases right with h | ⟨i, neg, eq⟩
      · grind
      specialize feasible i
      by_cases bad : r < x
      · have := OrderedRing.mul_pos (show 0 < -b i by grind) (show 0 < x-r by grind)
        grind
      grind
    obtain ⟨i, eq⟩ := cap x lo hi
    specialize feasible i
    grind
  · rintro ⟨eq, lo, hi⟩ i
    specialize hl i
    specialize hr i
    by_cases pos : 0 ≤ b i
    · have := OrderedRing.mul_nonneg pos (show 0 ≤ x-l by grind)
      grind
    have := OrderedRing.mul_nonneg (show 0 ≤ -b i by grind) (show 0 ≤ r-x by grind)
    grind

/-- Once consecutive comparisons split at p, one floor check suffices. -/
theorem anchor_knot_floor (v : Nat → F) (p n : Nat) (hp : p ≤ n)
    (down : ∀ j, j < p → v (j+1) ≤ v j)
    (up : ∀ j, p ≤ j → j < n → v j ≤ v (j+1))
    (y : F) : y ≤ v p ↔ ∀ j, j ≤ n → y ≤ v j := by
  constructor
  · intro base j hj
    suffices aux : ∀ d : Nat, ∀ k, k ≤ n → k ≤ p+d → p ≤ k+d → y ≤ v k by
      exact aux n j hj (by omega) (by omega)
    intro d
    induction d with
    | zero =>
      intro k _ h g
      have eq : k = p := by omega
      exact eq.symm ▸ base
    | succ d ih =>
      intro k hk h g
      by_cases lt : k < p
      · have step := down k lt
        have prev := ih (k+1) (by omega) (by omega) (by omega)
        grind
      by_cases eq : k = p
      · exact eq.symm ▸ base
      cases k with
      | zero => omega
      | succ k =>
        have step := up k (by omega) (by omega)
        have prev := ih k (by omega) (by omega) (by omega)
        grind
  · exact fun all => all p hp

/-- Reduce the continuum of value witnesses to one left endpoint test. -/
theorem anchor_span_certificate {I : Type} (a b : I → F) (l r y : F)
    (hl : ∀ i, y ≤ a i+b i*l) (hr : ∀ i, y ≤ a i+b i*r)
    (left : l = 0 ∨ ∃ i, 0 < b i ∧ a i+b i*l = y)
    (right : r = 1 ∨ ∃ i, b i < 0 ∧ a i+b i*r = y)
    (tight : ∃ i, a i+b i*l = y ∧ (l = r ∨ b i = 0))
    (x z : F) (hx : 0 ≤ x) (hu : x ≤ 1) (hz : y ≤ z) :
    (∀ i, z ≤ a i+b i*x) ↔ z = y ∧ l ≤ x ∧ x ≤ r := by
  apply anchor_compression a b l r y hl hr left right _ x z hx hu hz
  intro t lo hi
  obtain ⟨i, eq, alt⟩ := tight
  exact ⟨i, by grind⟩

/-- Extrapolating successive frontier edges to width one preserves
the descending order of slopes. Both edges pass through (h,v). -/
theorem anchor_projection_order (h v s t : F) (hw : h ≤ 1) (hs : t ≤ s) :
    v + t*(1-h) ≤ v + s*(1-h) := by
  have := OrderedRing.mul_nonneg (show 0 ≤ s-t by grind) (show 0 ≤ 1-h by grind)
  grind

/-- The normalized demand rises exactly when the extrapolated edge
clears the shifted intercept. The demand equations avoid division. -/
theorem anchor_demand_step (h k v w s c u z : F)
    (hk : h < k) (kw : k < 1) (edge : w-v = s*(k-h))
    (first : u*(1-h) = v-c) (second : z*(1-k) = w-c) :
    (u ≤ z ↔ c ≤ v+s*(1-h)) ∧ (z ≤ u ↔ v+s*(1-h) ≤ c) := by
  have id : (z-u)*((1-h)*(1-k)) = (v+s*(1-h)-c)*(k-h) := by
    calc
      _ = (z*(1-k))*(1-h) - (u*(1-h))*(1-k) := by grind
      _ = _ := by rw [second, first, show w = v+s*(k-h) by grind]; grind
  have pos := OrderedRing.mul_pos (show 0 < 1-h by grind) (show 0 < 1-k by grind)
  have step : 0 < k-h := by grind
  have cancel (x y a b : F) (ha : 0 < a) (hb : 0 < b) (eq : x*a = y*b) :
      0 ≤ x ↔ 0 ≤ y := by
    constructor
    · intro hx
      by_cases bad : y < 0
      · have := OrderedRing.mul_pos (show 0 < -y by grind) hb
        have := OrderedRing.mul_nonneg hx (show 0 ≤ a by grind)
        grind
      grind
    · intro hy
      by_cases bad : x < 0
      · have := OrderedRing.mul_pos (show 0 < -x by grind) ha
        have := OrderedRing.mul_nonneg hy (show 0 ≤ b by grind)
        grind
      grind
  have up := cancel _ _ _ _ pos step id
  have down := cancel (u-z) (c-(v+s*(1-h))) _ _ pos step (by grind)
  grind

/-- A single peak demand implements all constraints on one wall. -/
theorem anchor_budget_wall (d : Nat → F) (p n : Nat) (hp : p ≤ n)
    (rise : ∀ j, j < p → d j ≤ d (j+1))
    (fall : ∀ j, p ≤ j → j < n → d (j+1) ≤ d j)
    (capacity : F) : d p ≤ capacity ↔ ∀ j, j ≤ n → d j ≤ capacity := by
  have test := anchor_knot_floor (fun j => -d j) p n hp
    (by intro j hj; have := rise j hj; grind)
    (by intro j hj hn; have := fall j hj hn; grind) (-capacity)
  grind

/-- Eroding a budget interval gives every feasible band start. -/
theorem anchor_band_budget (ok : F → Prop) (l r x d : F) (hd : 0 ≤ d)
    (span : ∀ t, ok t ↔ l ≤ t ∧ t ≤ r) :
    (∀ t, x ≤ t → t ≤ x+d → ok t) ↔ l ≤ x ∧ x ≤ r-d := by
  have h : x ≤ x+d := by grind
  constructor
  · intro all
    have := (span x).mp (all x (by grind) h)
    have := (span (x+d)).mp (all _ h (by grind))
    grind
  · intro bounds t ht hu
    exact (span t).mpr (by grind)

/-- The slope sign selects the worse band endpoint. -/
theorem anchor_band_row [DecidableLT F] (a b x d y : F) (hd : 0 ≤ d) :
    (∀ t, x ≤ t → t ≤ x+d → y ≤ a+b*t) ↔
      y ≤ a+b*x+(if b < 0 then b*d else 0) := by
  have h : x ≤ x+d := by grind
  constructor
  · intro all
    have := all x (by grind) h
    have := all (x+d) h (by grind)
    split <;> grind
  · intro bound t ht hu
    split at bound
    · have := OrderedRing.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ x+d-t by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ t-x by grind)
      grind

/-- Opposing tight losses force growth even after relocating the band. -/
theorem anchor_band_growth (p q x z d e v w : F) (hp : 0 < p) (hq : 0 < q)
    (hd : d < e) (left : v+p*(x-z) ≤ w)
    (right : v+q*((z+e)-(x+d)) ≤ w) :
    p*q*(e-d) ≤ (p+q)*(w-v) ∧ v < w := by
  have a := OrderedRing.mul_nonneg (show 0 ≤ q by grind)
    (show 0 ≤ w-(v+p*(x-z)) by grind)
  have b := OrderedRing.mul_nonneg (show 0 ≤ p by grind)
    (show 0 ≤ w-(v+q*((z+e)-(x+d))) by grind)
  constructor
  · grind
  · by_cases h : z < x
    · have := OrderedRing.mul_pos hp (show 0 < x-z by grind)
      grind
    · have := OrderedRing.mul_pos hq (show 0 < (z+e)-(x+d) by grind)
      grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- A sweep need retain only a jointly extremal pair at each budget.
The left wall of that pair gives a canonical feasible start. -/
theorem band_sparse_pairs {I J : Type} (L : I → F) (U : J → F)
    (keep : I → J → Prop) (i : I) (j : J) (d : F)
    (active : keep i j) (lo : ∀ k, L k ≤ L i) (hi : ∀ k, U j ≤ U k) :
    (∃ x, (∀ k, L k ≤ x) ∧ (∀ k, x+d ≤ U k)) ↔
      ∀ k t, keep k t → d ≤ U t - L k := by
  constructor
  · rintro ⟨x, hx, hy⟩ k t _
    have := hx k
    have := hy t
    grind
  · intro bounds
    refine ⟨L i, lo, ?_⟩
    intro k
    have := bounds i j active
    have := hi k
    grind

/-- Invert a rising width constraint without division. The two equations
certify the coefficients of the corresponding loss line. -/
theorem band_inverse_row (c m a b d B : F) (hm : 0 < m)
    (ha : m*a = -c) (hb : m*b = 1) :
    d ≤ c+m*B ↔ a+b*d ≤ B := by
  have eq : m*(B-(a+b*d)) = c+m*B-d := by
    have h : m*b*d = d := by rw [hb, Lean.Grind.Semiring.one_mul]
    grind
  constructor
  · intro bound
    by_cases h : B < a+b*d
    · have := OrderedRing.mul_pos hm (show 0 < a+b*d-B by grind)
      grind
    · grind
  · intro bound
    have := OrderedRing.mul_nonneg (show 0 ≤ m by grind)
      (show 0 ≤ B-(a+b*d) by grind)
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Interpolate a feasible endpoint constraint, preserving tightness
when the same row supports both vertices. Use the right endpoint for
negative slopes and the left endpoint for positive slopes. -/
theorem band_row_segment (a b x y v w t : F) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : a ≤ v+b*x) (hy : a ≤ w+b*y) :
    a ≤ ((1-t)*v+t*w)+b*((1-t)*x+t*y) ∧
    (a = v+b*x → a = w+b*y → a = ((1-t)*v+t*w)+b*((1-t)*x+t*y)) := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind)
    (show 0 ≤ v+b*x-a by grind)
  have := OrderedRing.mul_nonneg ht (show 0 ≤ w+b*y-a by grind)
  constructor
  · grind
  · intro h k
    have h₁ := congrArg (fun r => (1-t)*r) h
    have h₂ := congrArg (fun r => t*r) k
    grind

/-- A common supporting wall on each side forces a unique optimum.
Zero budget coefficients allow either wall to be a domain constraint. -/
theorem band_pair_unique (x z v w p q : F)
    (h : 0 < p+q) (lo : x+p*v ≤ z+p*w) (hi : z-q*w ≤ x-q*v) :
    v ≤ w ∧ (w = v → z = x) := by
  constructor
  · by_cases lt : w < v
    · have := OrderedRing.mul_pos h (show 0 < v-w by grind)
      grind
    · grind
  · intro eq
    grind

/-- Two lengths supported by the same pair of walls give nested bands. -/
theorem band_pair_nested (x y d e v w p q : F) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (de : d < e) (lo : x+p*v = y+p*w)
    (hi : x+d-q*v = y+e-q*w) :
    v < w ∧ y ≤ x ∧ x+d ≤ y+e := by
  have vw : v < w := by
    by_cases h : w ≤ v
    · have := OrderedRing.mul_nonneg (show 0 ≤ p+q by grind)
        (show 0 ≤ v-w by grind)
      grind
    · grind
  have := OrderedRing.mul_nonneg hp (show 0 ≤ w-v by grind)
  have := OrderedRing.mul_nonneg hq (show 0 ≤ w-v by grind)
  grind

end Goodman.MomentGap

/- Pooling independent bands (moment_envelope.pool_bands).

Minimize the sum of convex polygonal losses V_i(d_i) at fixed sum D.
Each edge is a block of capacity equal to its horizontal length and
unit cost equal to its slope. Each band consumes its blocks in order.
A stable merge by slope then band index respects this order by convexity.
Consume D units from the merged stream, splitting the last block if needed.
Its price p (first price at zero) leaves all cheaper blocks full and all
dearer ones empty. The theorem below even allows competitors that ignore
the prefix condition. Summing reduced costs gives a supporting line at D.
At fixed D all optima agree outside the price tie, and every redistribution
within the tie respecting capacities and prefixes is optimal.

Increasing D only extends prefixes. Integrating each local start slope
therefore preserves nesting by the single-band policy. With k policies
and E edges the merge takes O(E log(k+1)) time and O(k) extra space.
-/
namespace Goodman.MomentGap
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Each entry records marginal loss, capacity, chosen and competing lengths. -/
structure BandAllocation (F : Type) where
  slope : F
  cap : F
  used : F
  alt : F

def BandAllocation.supports (p : F) (r : BandAllocation F) : Prop :=
  0 ≤ r.alt ∧ r.alt ≤ r.cap ∧
  (r.slope < p → r.used = r.cap) ∧ (p < r.slope → r.used = 0)

/-- Reduced cost is strict precisely when a non-marginal block changes. -/
theorem band_block_cost (p : F) (r : BandAllocation F) (h : r.supports p) :
    0 ≤ (r.slope-p)*(r.alt-r.used) ∧
    ((r.slope-p)*(r.alt-r.used) = 0 ↔ r.slope = p ∨ r.alt = r.used) := by
  unfold BandAllocation.supports at h
  by_cases a : r.slope = p
  · grind
  by_cases b : r.alt = r.used
  · grind
  by_cases c : p < r.slope
  · have := OrderedRing.mul_pos (show 0 < r.slope-p by grind)
      (show 0 < r.alt-r.used by grind)
    grind
  · have := OrderedRing.mul_pos (show 0 < p-r.slope by grind)
      (show 0 < r.used-r.alt by grind)
    grind

/-- A common marginal price supports the aggregate curve at every total.
At equal totals only blocks tied at the price may be reallocated. -/
theorem band_pool_support (p : F) (rs : List (BandAllocation F))
    (h : ∀ r ∈ rs, r.supports p) :
    let cost := (rs.map fun r => r.slope*(r.alt-r.used)).sum
    let change := (rs.map fun r => r.alt-r.used).sum
    p*change ≤ cost ∧
      (cost = p*change ↔ ∀ r ∈ rs, r.slope = p ∨ r.alt = r.used) := by
  induction rs with
  | nil => simp; grind
  | cons r rs ih =>
    have head := band_block_cost p r (h r (by simp))
    have tail := ih (by intro s hs; exact h s (by simp [hs]))
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    dsimp only at tail
    grind

/-- A residual total distributed among the blocks tied at the price. -/
def tieFill : List F → F → Prop
  | [], t => t = 0
  | c :: cs, t => ∃ x, 0 ≤ x ∧ x ≤ c ∧ tieFill cs (t-x)

/-- There are no holes in the set of attainable residual totals. -/
theorem tieFill_range (cs : List F) (h : ∀ c ∈ cs, 0 ≤ c) (t : F) :
    tieFill cs t ↔ 0 ≤ t ∧ t ≤ cs.sum := by
  induction cs generalizing t with
  | nil => simp [tieFill]; grind
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht : ∀ b ∈ cs, 0 ≤ b := by grind
    have hs : 0 ≤ cs.sum := by
      clear ih h
      induction cs with
      | nil => simp
      | cons b bs step =>
        have hb := ht b (by simp)
        have rest := step (by intro a ha; exact ht a (by simp [ha]))
        simp only [List.sum_cons]
        grind
    rw [tieFill, List.sum_cons]
    constructor
    · rintro ⟨x, hx, hy, hz⟩
      have := (ih ht _).mp hz
      grind
    · intro bounds
      by_cases e : t ≤ c
      · exact ⟨t, bounds.1, e, (ih ht _).mpr (by grind)⟩
      · exact ⟨c, hc, by grind, (ih ht _).mpr (by grind)⟩

/-- Fixing one band's tied increment leaves exactly these four bounds.
The reverse implication supplies simultaneous feasibility for all other bands. -/
theorem tie_projection (cs : List F) (h : ∀ c ∈ cs, 0 ≤ c) (cap t x : F) :
    (0 ≤ x ∧ x ≤ cap ∧ tieFill cs (t-x)) ↔
      0 ≤ x ∧ t-cs.sum ≤ x ∧ x ≤ cap ∧ x ≤ t := by
  rw [tieFill_range cs h]
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F]

/-- Independent subpool price certificates give a global supporting line
for the constrained cost. A transfer changes the two totals oppositely. -/
theorem pool_transfer_support (x y D p q a b c e : F)
    (left : p*(y-x) ≤ c-a) (right : q*((D-y)-(D-x)) ≤ e-b) :
    (p-q)*(y-x) ≤ (c+e)-(a+b) ∧
    ((p-q)*(y-x) = (c+e)-(a+b) ↔
      p*(y-x) = c-a ∧ q*((D-y)-(D-x)) = e-b) := by
  grind

/-- At a feasible pivot, every nonhorizontal support imposes just one
wall. A root is required only for a nonzero slope. -/
theorem pool_budget_line (a s u B r x : F) (ok : a+s*u ≤ B)
    (root : s ≠ 0 → a+s*r = B) :
    a+s*x ≤ B ↔ (s < 0 → r ≤ x) ∧ (0 < s → x ≤ r) := by
  by_cases zero : s = 0
  · grind
  have eq := root zero
  constructor
  · intro h
    constructor
    · intro neg
      by_cases bad : x < r
      · have := OrderedRing.mul_pos (show 0 < -s by grind) (show 0 < r-x by grind)
        grind
      grind
    · intro pos
      by_cases bad : r < x
      · have := OrderedRing.mul_pos pos (show 0 < x-r by grind)
        grind
      grind
  · intro h
    by_cases neg : s < 0
    · have := OrderedRing.mul_nonneg (show 0 ≤ -s by grind) (show 0 ≤ x-r by grind)
      grind
    have := OrderedRing.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ r-x by grind)
    grind

/-- Completeness of the budget test for any family of supports covering
the graph. The domain is restricted by the caller to feasible totals. -/
theorem pool_budget_profile {I : Type} (a s r : I → F) (u B x v : F)
    (pivot : ∀ i, a i+s i*u ≤ B)
    (roots : ∀ i, s i ≠ 0 → a i+s i*r i = B)
    (lower : ∀ i, a i+s i*x ≤ v)
    (contact : ∃ i, a i+s i*x = v) :
    v ≤ B ↔ ∀ i, (s i < 0 → r i ≤ x) ∧ (0 < s i → x ≤ r i) := by
  constructor
  · intro h i
    apply (pool_budget_line _ _ _ _ _ x (pivot i) (roots i)).mp
    have := lower i
    grind
  · intro h
    obtain ⟨i, eq⟩ := contact
    rw [← eq]
    exact (pool_budget_line _ _ _ _ _ x (pivot i) (roots i)).mpr (h i)

end Goodman.MomentGap

namespace Goodman.MomentGap

variable {R : Type} [CommRing R]

/-- Strip one linear factor at a time from a power-error sequence. -/
def stripErrors : List R → (Nat → R) → Nat → R
  | [], e => e
  | a :: roots, e => stripErrors roots (fun n => e (n+1) - a * e n)

/-- Filtering the difference is equivalent to multiplying the two
measures by the nodal polynomial, even without moment matching. -/
theorem stripErrors_tower (xs ys : List (R × R)) (roots : List R) (f : R → R) :
    stripErrors roots (fun n => tower f n xs - tower f n ys) =
      fun n => tower (nodal f roots) n xs - tower (nodal f roots) n ys := by
  induction roots generalizing f with
  | nil => rfl
  | cons a roots ih =>
    rw [stripErrors]
    have eq : (fun n => tower f (n+1) xs - tower f (n+1) ys -
        a * (tower f n xs - tower f n ys)) =
        (fun n => tower (fun x => f x * (x-a)) n xs -
          tower (fun x => f x * (x-a)) n ys) := by
      funext n
      rw [tower_step xs f a, tower_step ys f a]
      grind
    rw [eq, ih]
    rfl

/-- Finite triangular inversion. Knowing m filtered entries and the
initial matching segment recovers exactly m further errors. -/
theorem stripErrors_injective (roots : List R) (e g : Nat → R) (m : Nat)
    (initial : ∀ n < roots.length, e n = g n)
    (filtered : ∀ n < m, stripErrors roots e n = stripErrors roots g n) :
    ∀ n < roots.length + m, e n = g n := by
  induction roots generalizing e g with
  | nil => simpa [stripErrors] using filtered
  | cons a roots ih =>
    simp only [List.length_cons] at initial ⊢
    have step := ih (fun n => e (n+1) - a * e n) (fun n => g (n+1) - a * g n)
      (by intro n hn; rw [initial n (by omega), initial (n+1) (by omega)]) filtered
    intro n
    induction n with
    | zero => exact fun _ => initial 0 (by omega)
    | succ n prev =>
      intro hn
      have := step n (by omega)
      have := prev (by omega)
      grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The witness disappears on filtering. Choose the constant f to orient
the facet so the surviving moments are nonnegative. -/
theorem stripErrors_positive (xs ys : List (R × R)) (roots : List R) (f : R → R)
    (pos : ∀ z ∈ xs, 0 ≤ z.2 ∧ 0 ≤ z.1 ∧ 0 ≤ nodal f roots z.1)
    (zero : ∀ z ∈ ys, nodal f roots z.1 = 0) (n : Nat) :
    let t := stripErrors roots (fun k => tower f k xs - tower f k ys) n
    t = tower (nodal f roots) n xs ∧ 0 ≤ t := by
  have van : tower (nodal f roots) n ys = 0 := by
    unfold tower
    induction ys with
    | nil => rfl
    | cons z zs ih =>
      obtain ⟨x,w⟩ := z
      simp only [List.forall_mem_cons] at zero
      simp only [moment, zero.1, ih zero.2]
      grind
  have := tower_sign xs (nodal f roots) n pos
  dsimp only
  rw [stripErrors_tower]
  grind

/-- A tight decreasing coordinate certifies the entire feasible ray. -/
theorem error_ray_limit {I : Type} (v h : I → R) (i : I) (limit t : R)
    (base : ∀ j, 0 ≤ v j) (endpt : ∀ j, 0 ≤ v j + limit * h j)
    (tight : v i + limit * h i = 0) (dec : h i < 0) (ht : 0 ≤ t) :
    (∀ j, 0 ≤ v j + t * h j) ↔ t ≤ limit := by
  constructor
  · intro ok
    specialize ok i
    by_cases bad : limit < t
    · have := OrderedRing.mul_pos (show 0 < t-limit by grind) (show 0 < -h i by grind)
      grind
    grind
  · intro bound j
    by_cases pos : 0 ≤ h j
    · have := OrderedRing.mul_nonneg ht pos
      specialize base j
      grind
    have := OrderedRing.mul_nonneg (show 0 ≤ limit-t by grind) (show 0 ≤ -h j by grind)
    specialize endpt j
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A supporting line bounds expected depletion at a prescribed mean. -/
theorem depletion_line (xs : List (R × R)) (f : R → R) (b s : R)
    (ok : ∀ z ∈ xs, 0 ≤ z.2 ∧ f z.1 ≤ b + s*z.1) :
    moment f xs ≤ b * moment (fun _ => 1) xs + s * moment id xs := by
  induction xs with
  | nil => simp only [moment]; grind
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at ok
    specialize ih ok.2
    have h := OrderedRing.mul_nonneg ok.1.1
      (show 0 ≤ b + s*x - f x by have := ok.1.2; grind)
    simp only [moment, id_eq]
    grind

/-- Each root may have its own supporting line. Only the limiting
root needs a contact law, which can be supported on two points. -/
theorem uniform_error_scale {I : Type} (grid : R → Prop) (μ : R)
    (v b s : I → R) (cost : I → R → R) (i : I) (L t : R)
    (major : ∀ j x, grid x → cost j x ≤ b j + s j*x)
    (base : ∀ j, 0 ≤ v j)
    (safe : ∀ j, L * (b j + s j*μ) ≤ v j)
    (tight : L * (b i + s i*μ) = v i)
    (pos : 0 < b i + s i*μ) (ht : 0 ≤ t)
    (contact : List (R × R))
    (valid : ∀ z ∈ contact, 0 ≤ z.2 ∧ grid z.1)
    (mass : moment (fun _ => 1) contact = 1)
    (mean : moment id contact = μ)
    (attain : moment (cost i) contact = b i + s i*μ) :
    (∀ xs : List (R × R), (∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1) →
      moment (fun _ => 1) xs = 1 → moment id xs = μ →
      ∀ j, t * moment (cost j) xs ≤ v j) ↔ t ≤ L := by
  constructor
  · intro all
    have h := all contact valid mass mean i
    rw [attain] at h
    by_cases bad : L < t
    · have := OrderedRing.mul_pos (show 0 < t-L by grind) pos
      grind
    grind
  · intro bound xs ok one avg j
    have h := depletion_line xs (cost j) (b j) (s j) (by
      intro z hz
      exact ⟨(ok z hz).1, major j _ (ok z hz).2⟩)
    rw [one, avg] at h
    have upper := (error_ray_limit v (fun k => -(b k + s k*μ)) i L t base
      (by intro k; specialize safe k; grind) (by grind) (by grind) ht).mpr bound j
    have := OrderedRing.mul_nonneg ht
      (show 0 ≤ b j + s j*μ - moment (cost j) xs by grind)
    grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Express the moment of an affine function through mass and mean. -/
private theorem affine_moment (xs : List (K × K)) (a b u v : K) :
    moment (fun x => (b-x)*u + (x-a)*v) xs =
      (b*u - a*v)*moment (fun _ => 1) xs + (v-u)*moment id xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, id_eq, ih]
    grind

/-- A scaled pointwise bound transfers to a scaled moment bound. -/
private theorem segment_moment_bound (xs : List (K × K)) (cost : K → K)
    (a b u v : K)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧
      (b-a)*cost z.1 ≤ (b-z.1)*u + (z.1-a)*v) :
    (b-a)*moment cost xs ≤ moment (fun x => (b-x)*u + (x-a)*v) xs := by
  induction xs with
  | nil => simp [moment, Lean.Grind.Semiring.mul_zero]
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hs
    have tail := ih hs.2
    have head := OrderedRing.mul_nonneg hs.1.1
      (show 0 ≤ ((b-x)*u+(x-a)*v) - (b-a)*cost x by grind)
    simp only [moment]
    grind

/-- If a line segment dominates the cost on the support and its two
endpoint values are at most M, then every unit-mass law with mean in
the segment has moment at most M. Multiplying by a nonnegative scale
and comparing with a root budget gives the certified load bound. -/
theorem interval_segment_bound (xs : List (K × K)) (cost : K → K)
    (a b u v μ M T W : K)
    (hab : a < b) (hμlo : a ≤ μ) (hμhi : μ ≤ b)
    (hmass : moment (fun _ => 1) xs = 1)
    (hmean : moment id xs = μ)
    (hu : u ≤ M) (hv : v ≤ M) (hT : 0 ≤ T) (hW : T*M ≤ W)
    (hs : ∀ z ∈ xs, 0 ≤ z.2 ∧
      (b-a)*cost z.1 ≤ (b-z.1)*u + (z.1-a)*v) :
    T * moment cost xs ≤ W := by
  have sum := segment_moment_bound xs cost a b u v hs
  have line := affine_moment xs a b u v
  have linear : moment (fun x => (b-x)*u + (x-a)*v) xs =
      (b-μ)*u + (μ-a)*v := by
    rw [line, hmass, hmean]
    grind
  have leM : (b-μ)*u + (μ-a)*v ≤ (b-a)*M := by
    have h1 := OrderedRing.mul_nonneg (show 0 ≤ b-μ by grind)
      (show 0 ≤ M-u by grind)
    have h2 := OrderedRing.mul_nonneg (show 0 ≤ μ-a by grind)
      (show 0 ≤ M-v by grind)
    grind
  have cM : moment cost xs ≤ M := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left
      (show 0 < b-a by grind)).mp
    grind
  have h := OrderedRing.mul_nonneg hT (show 0 ≤ M - moment cost xs by grind)
  grind

/-- A contact law inside the mean interval attains the maximum load.
If every admissible law satisfies a common scale budget, then the
scale cannot exceed the value certified by this contact. -/
theorem interval_contact_limit (xs : List (K × K)) (cost : K → K)
    (lo hi μ M W T t : K)
    (hμlo : lo ≤ μ) (hμhi : μ ≤ hi)
    (hvalid : ∀ z ∈ xs, 0 ≤ z.2)
    (hmass : moment (fun _ => 1) xs = 1)
    (hmean : moment id xs = μ)
    (hM : 0 < M) (tight : T*M = W)
    (attain : moment cost xs = M)
    (all : ∀ ys : List (K × K), (∀ z ∈ ys, 0 ≤ z.2) →
      moment (fun _ => 1) ys = 1 → lo ≤ moment id ys → moment id ys ≤ hi →
      t * moment cost ys ≤ W) :
    t ≤ T := by
  have h := all xs hvalid hmass (by grind) (by grind)
  rw [attain] at h
  have m : M*t ≤ M*T := by grind
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left hM).mp m

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Horner evaluation in ascending coefficient order. -/
def intervalPoly (coeffs : List K) (x : K) : K :=
  match coeffs with
  | [] => 0
  | c :: cs => c + x * intervalPoly cs x

/-- Contract a coefficient list with a moment sequence. -/
def intervalPolyMoment (coeffs : List K) (m : Nat → K) : K :=
  match coeffs with
  | [] => 0
  | c :: cs => c * m 0 + intervalPolyMoment cs (fun n => m (n+1))

/-- Endpoint selected by the sign of the leading coefficient. -/
noncomputable def intervalLead (lead lo hi : K) : K := by
  classical
  exact if 0 ≤ lead then lead * hi else lead * lo

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem moment_zero (xs : List (K × K)) : moment (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp [moment, ih]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem moment_add (f g : K → K) (xs : List (K × K)) :
    moment (fun x => f x + g x) xs = moment f xs + moment g xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, ih]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem moment_scale (c : K) (f : K → K) (xs : List (K × K)) :
    moment (fun x => c * f x) xs = c * moment f xs := by
  induction xs with
  | nil => simp [moment]; grind
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp only [moment, ih]
    grind

theorem moment_nonneg_le (f g : K → K) (xs : List (K × K))
    (hw : ∀ z ∈ xs, 0 ≤ z.2) (hfg : ∀ z ∈ xs, f z.1 ≤ g z.1) :
    moment f xs ≤ moment g xs := by
  induction xs with
  | nil => simp [moment]
  | cons z zs ih =>
    obtain ⟨x,w⟩ := z
    simp only [List.forall_mem_cons] at hw hfg
    have head := OrderedRing.mul_nonneg hw.1 (show 0 ≤ g x - f x by have := hfg.1; grind)
    have tail := ih hw.2 hfg.2
    simp only [moment]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem moment_intervalPoly_shift (coeffs : List K) (xs : List (K × K)) (d : Nat) :
    moment (fun x => x^d * intervalPoly coeffs x) xs =
      intervalPolyMoment coeffs (fun n => moment (fun x => x^(d+n)) xs) := by
  induction coeffs generalizing d with
  | nil =>
    simp only [intervalPoly, intervalPolyMoment]
    have hzero : (fun x : K => x^d * 0) = fun _ => 0 := by funext x; grind
    rw [hzero, moment_zero]
  | cons c cs ih =>
    simp only [intervalPoly, intervalPolyMoment]
    have point : (fun x => x^d * (c + x * intervalPoly cs x)) =
        (fun x => c * x^d + x^(d+1) * intervalPoly cs x) := by
      funext x
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    rw [point, moment_add, moment_scale]
    have h := ih (d+1)
    rw [h]
    simp only [Nat.add_zero]
    congr 2
    funext n
    rw [Nat.add_assoc, Nat.add_comm 1 n]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem moment_intervalPoly (coeffs : List K) (xs : List (K × K)) :
    moment (fun x => intervalPoly coeffs x) xs =
      intervalPolyMoment coeffs (fun n => moment (fun x => x^n) xs) := by
  have h := moment_intervalPoly_shift coeffs xs 0
  have hpoint : (fun x : K => x^0 * intervalPoly coeffs x) =
      fun x => intervalPoly coeffs x := by
    funext x
    rw [Lean.Grind.Semiring.pow_zero]
    exact Lean.Grind.Semiring.one_mul _
  rw [hpoint] at h
  simpa [Nat.zero_add] using h

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem intervalPolyMoment_append_last (lower : List K) (lead : K) (m : Nat → K) :
    intervalPolyMoment (lower ++ [lead]) m =
      intervalPolyMoment lower m + lead * m lower.length := by
  induction lower generalizing m with
  | nil => simp [intervalPolyMoment]; grind
  | cons c cs ih =>
    simp only [List.cons_append, intervalPolyMoment, List.length_cons]
    rw [ih (fun n => m (n+1))]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem intervalPolyMoment_congr (coeffs : List K) (m m' : Nat → K)
    (h : ∀ n < coeffs.length, m n = m' n) :
    intervalPolyMoment coeffs m = intervalPolyMoment coeffs m' := by
  induction coeffs generalizing m m' with
  | nil => simp [intervalPolyMoment]
  | cons c cs ih =>
    simp only [intervalPolyMoment, List.length_cons] at h ⊢
    have h0 := h 0 (by omega)
    have hs : ∀ n < cs.length, (fun k => m (k+1)) n = (fun k => m' (k+1)) n := by
      intro n hn
      exact h (n+1) (by omega)
    rw [h0, ih _ _ hs]

/-- A degree-at-most-k polynomial majorant bounds every feasible law.
The first k moments are fixed and moment k lies in [lo,hi].  The
leading coefficient chooses the endpoint that gives the upper bound. -/
theorem intervalPoly_bound (grid : K → Prop) (cost : K → K)
    (lower : List K) (lead lo hi : K) (μ : Nat → K)
    (major : ∀ x, grid x → cost x ≤ intervalPoly (lower ++ [lead]) x)
    (xs : List (K × K))
    (valid : ∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1)
    (hmatch : ∀ n < lower.length, moment (fun x => x^n) xs = μ n)
    (hlo : lo ≤ moment (fun x => x^(lower.length)) xs)
    (hhi : moment (fun x => x^(lower.length)) xs ≤ hi) :
    moment cost xs ≤ intervalPolyMoment lower μ + intervalLead lead lo hi := by
  have hmono := moment_nonneg_le cost (fun x => intervalPoly (lower ++ [lead]) x) xs
    (fun z hz => (valid z hz).1) (fun z hz => major z.1 (valid z hz).2)
  have mp := moment_intervalPoly (lower ++ [lead]) xs
  have split := intervalPolyMoment_append_last lower lead (fun n => moment (fun x => x^n) xs)
  have congr := intervalPolyMoment_congr lower (fun n => moment (fun x => x^n) xs) μ hmatch
  rw [mp, split, congr] at hmono
  apply le_trans hmono
  unfold intervalLead
  by_cases h : 0 ≤ lead
  · simp only [h, ↓reduceIte]
    have hm := OrderedRing.mul_nonneg h (show 0 ≤ hi - moment (fun x => x^(lower.length)) xs by grind)
    grind
  · simp only [h, ↓reduceIte]
    have hle : lead ≤ 0 := by grind
    have hm := OrderedRing.mul_nonneg (show 0 ≤ -lead by grind)
      (show 0 ≤ moment (fun x => x^(lower.length)) xs - lo by grind)
    grind

/-- The common scale is sharp exactly when one root attains its majorant
bound at a feasible contact law. -/
theorem intervalPoly_scale {I : Type} (grid : K → Prop)
    (cost : I → K → K) (lower : I → List K) (lead : I → K)
    (deg : Nat) (hlen : ∀ j, (lower j).length = deg)
    (lo hi : K) (μ : Nat → K) (bound v : I → K) (i : I) (L t : K)
    (major : ∀ j x, grid x → cost j x ≤ intervalPoly (lower j ++ [lead j]) x)
    (bound_eq : ∀ j, bound j = intervalPolyMoment (lower j) μ +
      intervalLead (lead j) lo hi)
    (base : ∀ j, 0 ≤ v j)
    (safe : ∀ j, L * bound j ≤ v j)
    (tight : L * bound i = v i)
    (pos : 0 < bound i) (ht : 0 ≤ t)
    (contact : List (K × K))
    (validc : ∀ z ∈ contact, 0 ≤ z.2 ∧ grid z.1)
    (matchc : ∀ n < deg, moment (fun x => x^n) contact = μ n)
    (clolo : lo ≤ moment (fun x => x^deg) contact)
    (clohi : moment (fun x => x^deg) contact ≤ hi)
    (attain : moment (cost i) contact = bound i) :
    (∀ xs : List (K × K), (∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1) →
      (∀ n < deg, moment (fun x => x^n) xs = μ n) →
      lo ≤ moment (fun x => x^deg) xs → moment (fun x => x^deg) xs ≤ hi →
      ∀ j, t * moment (cost j) xs ≤ v j) ↔ t ≤ L := by
  constructor
  · intro all
    have h := all contact validc matchc clolo clohi i
    rw [attain, ← tight] at h
    have m : bound i * t ≤ bound i * L := by grind
    exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp m
  · intro boundL xs valid hmatch hlo hhi j
    have hb : moment (cost j) xs ≤ bound j := by
      rw [bound_eq j]
      apply intervalPoly_bound grid (cost j) (lower j) (lead j) lo hi μ (major j) xs valid
      · intro n hn; rw [hlen j] at hn; exact hmatch n hn
      · rwa [hlen j]
      · rwa [hlen j]
    have hmul : t * moment (cost j) xs ≤ t * bound j := by
      have := OrderedRing.mul_nonneg ht (show 0 ≤ bound j - moment (cost j) xs by grind)
      grind
    by_cases b : 0 ≤ bound j
    · have hLb : t * bound j ≤ L * bound j := by
        have := OrderedRing.mul_nonneg (show 0 ≤ L - t by grind) b
        grind
      exact le_trans hmul (le_trans hLb (safe j))
    · have := OrderedRing.mul_nonneg ht (show 0 ≤ -bound j by grind)
      have := base j
      grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The sum of the two endpoint contributions from independent
coefficient signs. -/
noncomputable def intervalLead2 (lead0 lead1 lo0 hi0 lo1 hi1 : K) : K :=
  intervalLead lead0 lo0 hi0 + intervalLead lead1 lo1 hi1

/-- A single leading term is bounded by its sign-selected endpoint. -/
theorem intervalLead_bound (lead lo hi x : K) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    lead * x ≤ intervalLead lead lo hi := by
  unfold intervalLead
  by_cases h : 0 ≤ lead
  · simp only [h, ↓reduceIte]
    have hm := OrderedRing.mul_nonneg h (show 0 ≤ hi - x by grind)
    grind
  · simp only [h, ↓reduceIte]
    have hle : lead ≤ 0 := by grind
    have hm := OrderedRing.mul_nonneg (show 0 ≤ -lead by grind)
      (show 0 ≤ x - lo by grind)
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Append two leading coefficients to a polynomial moment functional. -/
theorem intervalPolyMoment_append_two (lower : List K) (a b : K) (m : Nat → K) :
    intervalPolyMoment (lower ++ [a, b]) m =
      intervalPolyMoment lower m + a * m lower.length + b * m (lower.length+1) := by
  have hlist : lower ++ [a, b] = (lower ++ [a]) ++ [b] := by simp
  rw [hlist, intervalPolyMoment_append_last (lower ++ [a]) b m,
    intervalPolyMoment_append_last lower a m]
  have hlen : (lower ++ [a]).length = lower.length + 1 := by simp
  rw [hlen]

/-- A degree-at-most-k+1 majorant bounds every feasible law when the
first k moments are fixed and the next two lie in a rectangle. -/
theorem intervalPoly_bound2 (grid : K → Prop) (cost : K → K)
    (lower : List K) (lead0 lead1 lo0 hi0 lo1 hi1 : K) (μ : Nat → K)
    (major : ∀ x, grid x → cost x ≤ intervalPoly (lower ++ [lead0, lead1]) x)
    (xs : List (K × K))
    (valid : ∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1)
    (hmatch : ∀ n < lower.length, moment (fun x => x^n) xs = μ n)
    (hlo0 : lo0 ≤ moment (fun x => x^(lower.length)) xs)
    (hhi0 : moment (fun x => x^(lower.length)) xs ≤ hi0)
    (hlo1 : lo1 ≤ moment (fun x => x^(lower.length+1)) xs)
    (hhi1 : moment (fun x => x^(lower.length+1)) xs ≤ hi1) :
    moment cost xs ≤ intervalPolyMoment lower μ +
      intervalLead2 lead0 lead1 lo0 hi0 lo1 hi1 := by
  have hmono := moment_nonneg_le cost
    (fun x => intervalPoly (lower ++ [lead0, lead1]) x) xs
    (fun z hz => (valid z hz).1) (fun z hz => major z.1 (valid z hz).2)
  have mp := moment_intervalPoly (lower ++ [lead0, lead1]) xs
  have split := intervalPolyMoment_append_two lower lead0 lead1
    (fun n => moment (fun x => x^n) xs)
  have congr := intervalPolyMoment_congr lower
    (fun n => moment (fun x => x^n) xs) μ hmatch
  rw [mp, split, congr] at hmono
  have h0 := intervalLead_bound lead0 lo0 hi0
    (moment (fun x => x^(lower.length)) xs) hlo0 hhi0
  have h1 := intervalLead_bound lead1 lo1 hi1
    (moment (fun x => x^(lower.length+1)) xs) hlo1 hhi1
  unfold intervalLead2
  grind

/-- The common scale is sharp exactly when one root attains its
majorant bound at a feasible contact law in the two-moment box. -/
theorem intervalPoly_scale2 {I : Type} (grid : K → Prop)
    (cost : I → K → K) (lower : I → List K)
    (lead0 lead1 : I → K) (deg : Nat)
    (hlen : ∀ j, (lower j).length = deg)
    (lo0 hi0 lo1 hi1 : K) (μ : Nat → K) (bound v : I → K) (i : I)
    (L t : K)
    (major : ∀ j x, grid x →
      cost j x ≤ intervalPoly (lower j ++ [lead0 j, lead1 j]) x)
    (bound_eq : ∀ j, bound j = intervalPolyMoment (lower j) μ +
      intervalLead2 (lead0 j) (lead1 j) lo0 hi0 lo1 hi1)
    (base : ∀ j, 0 ≤ v j)
    (safe : ∀ j, L * bound j ≤ v j)
    (tight : L * bound i = v i)
    (pos : 0 < bound i) (ht : 0 ≤ t)
    (contact : List (K × K))
    (validc : ∀ z ∈ contact, 0 ≤ z.2 ∧ grid z.1)
    (matchc : ∀ n < deg, moment (fun x => x^n) contact = μ n)
    (clolo0 : lo0 ≤ moment (fun x => x^deg) contact)
    (clohi0 : moment (fun x => x^deg) contact ≤ hi0)
    (clolo1 : lo1 ≤ moment (fun x => x^(deg+1)) contact)
    (clohi1 : moment (fun x => x^(deg+1)) contact ≤ hi1)
    (attain : moment (cost i) contact = bound i) :
    (∀ xs : List (K × K), (∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1) →
      (∀ n < deg, moment (fun x => x^n) xs = μ n) →
      lo0 ≤ moment (fun x => x^deg) xs →
      moment (fun x => x^deg) xs ≤ hi0 →
      lo1 ≤ moment (fun x => x^(deg+1)) xs →
      moment (fun x => x^(deg+1)) xs ≤ hi1 →
      ∀ j, t * moment (cost j) xs ≤ v j) ↔ t ≤ L := by
  constructor
  · intro all
    have h := all contact validc matchc clolo0 clohi0 clolo1 clohi1 i
    rw [attain, ← tight] at h
    have m : bound i * t ≤ bound i * L := by grind
    exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp m
  · intro boundL xs valid hmatch hlo0 hhi0 hlo1 hhi1 j
    have hb : moment (cost j) xs ≤ bound j := by
      rw [bound_eq j]
      apply intervalPoly_bound2 grid (cost j) (lower j) (lead0 j) (lead1 j)
        lo0 hi0 lo1 hi1 μ (major j) xs valid
      · intro n hn; rw [hlen j] at hn; exact hmatch n hn
      · rwa [hlen j]
      · rwa [hlen j]
      · rw [hlen j]; exact hlo1
      · rw [hlen j]; exact hhi1
    have hmul : t * moment (cost j) xs ≤ t * bound j := by
      have := OrderedRing.mul_nonneg ht (show 0 ≤ bound j - moment (cost j) xs by grind)
      grind
    by_cases b : 0 ≤ bound j
    · have hLb : t * bound j ≤ L * bound j := by
        have := OrderedRing.mul_nonneg (show 0 ≤ L - t by grind) b
        grind
      exact le_trans hmul (le_trans hLb (safe j))
    · have := OrderedRing.mul_nonneg ht (show 0 ≤ -bound j by grind)
      have := base j
      grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The sum of the three endpoint contributions from independent
coefficient signs. -/
noncomputable def intervalLead3
    (lead0 lead1 lead2 lo0 hi0 lo1 hi1 lo2 hi2 : K) : K :=
  intervalLead lead0 lo0 hi0 + intervalLead lead1 lo1 hi1 +
    intervalLead lead2 lo2 hi2

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Append three leading coefficients to a polynomial moment functional. -/
theorem intervalPolyMoment_append_three (lower : List K) (a b c : K)
    (m : Nat → K) :
    intervalPolyMoment (lower ++ [a, b, c]) m =
      intervalPolyMoment lower m + a * m lower.length +
        b * m (lower.length+1) + c * m (lower.length+2) := by
  have hlist : lower ++ [a, b, c] = (lower ++ [a, b]) ++ [c] := by simp
  rw [hlist, intervalPolyMoment_append_last (lower ++ [a, b]) c m,
    intervalPolyMoment_append_two lower a b m]
  have hlen : (lower ++ [a, b]).length = lower.length + 2 := by simp
  rw [hlen]

/-- A degree-at-most-k+2 majorant bounds every feasible law when the
first k moments are fixed and the next three lie in a box. -/
theorem intervalPoly_bound3 (grid : K → Prop) (cost : K → K)
    (lower : List K) (lead0 lead1 lead2 : K) (μ : Nat → K)
    (lo0 hi0 lo1 hi1 lo2 hi2 : K)
    (major : ∀ x, grid x →
      cost x ≤ intervalPoly (lower ++ [lead0, lead1, lead2]) x)
    (xs : List (K × K))
    (valid : ∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1)
    (hmatch : ∀ n < lower.length, moment (fun x => x^n) xs = μ n)
    (hlo0 : lo0 ≤ moment (fun x => x^(lower.length)) xs)
    (hhi0 : moment (fun x => x^(lower.length)) xs ≤ hi0)
    (hlo1 : lo1 ≤ moment (fun x => x^(lower.length+1)) xs)
    (hhi1 : moment (fun x => x^(lower.length+1)) xs ≤ hi1)
    (hlo2 : lo2 ≤ moment (fun x => x^(lower.length+2)) xs)
    (hhi2 : moment (fun x => x^(lower.length+2)) xs ≤ hi2) :
    moment cost xs ≤ intervalPolyMoment lower μ +
      intervalLead3 lead0 lead1 lead2 lo0 hi0 lo1 hi1 lo2 hi2 := by
  have hmono := moment_nonneg_le cost
    (fun x => intervalPoly (lower ++ [lead0, lead1, lead2]) x) xs
    (fun z hz => (valid z hz).1) (fun z hz => major z.1 (valid z hz).2)
  have mp := moment_intervalPoly (lower ++ [lead0, lead1, lead2]) xs
  have split := intervalPolyMoment_append_three lower lead0 lead1 lead2
    (fun n => moment (fun x => x^n) xs)
  have congr := intervalPolyMoment_congr lower
    (fun n => moment (fun x => x^n) xs) μ hmatch
  rw [mp, split, congr] at hmono
  have h0 := intervalLead_bound lead0 lo0 hi0
    (moment (fun x => x^(lower.length)) xs) hlo0 hhi0
  have h1 := intervalLead_bound lead1 lo1 hi1
    (moment (fun x => x^(lower.length+1)) xs) hlo1 hhi1
  have h2 := intervalLead_bound lead2 lo2 hi2
    (moment (fun x => x^(lower.length+2)) xs) hlo2 hhi2
  unfold intervalLead3
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Sum the independently selected endpoint contributions of a tail. -/
noncomputable def intervalLeadList : List K → List K → List K → K
  | [], [], [] => 0
  | a :: as, l :: ls, h :: hs =>
      intervalLead a l h + intervalLeadList as ls hs
  | _, _, _ => 0

/-- Contract a tail of polynomial coefficients with consecutive moments. -/
def intervalTailMoment (tails : List K) (m : Nat → K) (start : Nat) : K :=
  match tails with
  | [] => 0
  | a :: as => a * m start + intervalTailMoment as m (start+1)

/-- Pointwise interval bounds on a consecutive block of moments. -/
def intervalBounds3 : List K → List K → List K → (Nat → K) → Nat → Prop
  | [], [], [], _, _ => True
  | _a :: as, l :: ls, h :: hs, m, start =>
      l ≤ m start ∧ m start ≤ h ∧ intervalBounds3 as ls hs m (start+1)
  | _, _, _, _, _ => False

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Appending any finite tail adds its consecutive moment contraction. -/
theorem intervalPolyMoment_append_list (lower tails : List K) (m : Nat → K) :
    intervalPolyMoment (lower ++ tails) m =
      intervalPolyMoment lower m + intervalTailMoment tails m lower.length := by
  induction tails generalizing lower with
  | nil => simp [intervalTailMoment]; grind
  | cons a as ih =>
    have hlist : lower ++ a :: as = (lower ++ [a]) ++ as := by simp
    rw [hlist, ih (lower ++ [a]), intervalPolyMoment_append_last lower a m]
    simp only [intervalTailMoment, List.length_append, List.length_cons,
      List.length_nil]
    grind

/-- A sign-selected endpoint majorizes each term of a bounded tail. -/
theorem intervalLeadList_bound (tails los his : List K) (m : Nat → K) (start : Nat)
    (h : intervalBounds3 tails los his m start) :
    intervalTailMoment tails m start ≤ intervalLeadList tails los his := by
  induction tails generalizing los his m start with
  | nil =>
    cases los <;> cases his <;> simp [intervalBounds3, intervalTailMoment,
      intervalLeadList] at h ⊢
  | cons a as ih =>
    cases los with
    | nil => simp [intervalBounds3] at h
    | cons l ls =>
      cases his with
      | nil => simp [intervalBounds3] at h
      | cons hh hs =>
        simp only [intervalBounds3] at h
        obtain ⟨hlo, hhi, hrest⟩ := h
        simp only [intervalTailMoment, intervalLeadList]
        have hhead := intervalLead_bound a l hh (m start) hlo hhi
        have htail := ih ls hs m (start+1) hrest
        grind

/-- A degree-at-most-k+r majorant bounds every feasible law when the
first k moments are fixed and the next r moments lie in independent
intervals represented by the lists `los` and `his`. -/
theorem intervalPoly_boundList (grid : K → Prop) (cost : K → K)
    (lower tails los his : List K) (μ : Nat → K)
    (major : ∀ x, grid x → cost x ≤ intervalPoly (lower ++ tails) x)
    (xs : List (K × K))
    (valid : ∀ z ∈ xs, 0 ≤ z.2 ∧ grid z.1)
    (hmatch : ∀ n < lower.length, moment (fun x => x^n) xs = μ n)
    (hb : intervalBounds3 tails los his
      (fun n => moment (fun x => x^n) xs) lower.length) :
    moment cost xs ≤ intervalPolyMoment lower μ +
      intervalLeadList tails los his := by
  have hmono := moment_nonneg_le cost
    (fun x => intervalPoly (lower ++ tails) x) xs
    (fun z hz => (valid z hz).1) (fun z hz => major z.1 (valid z hz).2)
  have mp := moment_intervalPoly (lower ++ tails) xs
  have split := intervalPolyMoment_append_list lower tails
    (fun n => moment (fun x => x^n) xs)
  have congr := intervalPolyMoment_congr lower
    (fun n => moment (fun x => x^n) xs) μ hmatch
  rw [mp, split, congr] at hmono
  have htail := intervalLeadList_bound tails los his
    (fun n => moment (fun x => x^n) xs) lower.length hb
  grind

end Goodman.MomentGap

namespace Goodman.MomentGap
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Weighted sum of a finite list of constraint functions. -/
def constraintSum (terms : List (K × (K → K))) (x : K) : K :=
  (terms.map fun t => t.1 * t.2 x).sum

/-- A nonnegative combination of constraints has nonnegative expectation. -/
theorem constraint_moment_nonneg (terms : List (K × (K → K)))
    (xs : List (K × K))
    (hlam : ∀ t ∈ terms, 0 ≤ t.1)
    (hmom : ∀ t ∈ terms, 0 ≤ moment t.2 xs) :
    0 ≤ moment (constraintSum terms) xs := by
  induction terms with
  | nil =>
    have hzero : constraintSum [] = fun _ => (0 : K) := by
      funext x
      simp [constraintSum]
    rw [hzero, moment_zero]
    grind
  | cons t ts ih =>
    obtain ⟨lam, g⟩ := t
    have hl : 0 ≤ lam := hlam (lam, g) (by simp)
    have hg : 0 ≤ moment g xs := hmom (lam, g) (by simp)
    have hh := OrderedRing.mul_nonneg hl hg
    have ht := ih (fun u hu => hlam u (by simp [hu]))
      (fun u hu => hmom u (by simp [hu]))
    change 0 ≤ moment
      (fun x => lam * g x + constraintSum ts x) xs
    rw [moment_add, moment_scale]
    grind

/-- If a polynomial majorizes cost plus a nonnegative combination of
constraints pointwise, then its expectation majorizes the cost.
This is the finite dual certificate used for polytope optima. -/
theorem dual_majorant_bound (xs : List (K × K)) (cost poly : K → K)
    (terms : List (K × (K → K)))
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hpoint : ∀ z ∈ xs,
      cost z.1 + constraintSum terms z.1 ≤ poly z.1)
    (hlam : ∀ t ∈ terms, 0 ≤ t.1)
    (hmom : ∀ t ∈ terms, 0 ≤ moment t.2 xs) :
    moment cost xs ≤ moment poly xs := by
  have hmono := moment_nonneg_le
    (fun x => cost x + constraintSum terms x) poly xs hw
    (fun z hz => hpoint z hz)
  have hsum := moment_add cost (constraintSum terms) xs
  have hnon := constraint_moment_nonneg terms xs hlam hmom
  rw [hsum] at hmono
  grind

/-- A nonnegative weighted sum that vanishes has every term zero. -/
theorem moment_zero_terms (g : K → K) (xs : List (K × K))
    (hw : ∀ z ∈ xs, 0 ≤ z.2) (hg : ∀ z ∈ xs, 0 ≤ g z.1)
    (hzero : moment g xs = 0) :
    ∀ z ∈ xs, z.2 * g z.1 = 0 := by
  induction xs with
  | nil => simp [moment]
  | cons z zs ih =>
    obtain ⟨x, w⟩ := z
    simp only [List.forall_mem_cons] at hw hg
    have hhead : 0 ≤ w * g x := OrderedRing.mul_nonneg hw.1 hg.1
    have htail : 0 ≤ moment g zs :=
      moment_nonneg_le (fun _ => 0) g zs hw.2 (fun q hq => hg.2 q hq) |>
        fun h => by rwa [moment_zero] at h
    have hsum : w * g x + moment g zs = 0 := by simpa [moment] using hzero
    have hw0 : w * g x = 0 := by grind
    have ht0 : moment g zs = 0 := by grind
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simpa using hw0
    · exact ih hw.2 hg.2 ht0 q hq

/-- Equality in a dual majorant forces complementary slackness:
every positive-mass support node has zero majorant gap. -/
theorem moment_eq_gap_zero (cost poly : K → K) (xs : List (K × K))
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hgap : ∀ z ∈ xs, 0 ≤ poly z.1 - cost z.1)
    (heq : moment cost xs = moment poly xs) :
    ∀ z ∈ xs, z.2 * (poly z.1 - cost z.1) = 0 := by
  have hpoly : poly = fun x => cost x + (poly x - cost x) := by
    funext x
    grind
  rw [hpoly, moment_add] at heq
  have hzero : moment (fun x => poly x - cost x) xs = 0 := by grind
  exact moment_zero_terms (fun x => poly x - cost x) xs hw hgap hzero


/-- Equality in a constraint-combination zero also forces every
positive-multiplier constraint to have zero expectation. -/
theorem constraint_moment_eq_zero (terms : List (K × (K → K)))
    (xs : List (K × K))
    (hlam : ∀ t ∈ terms, 0 ≤ t.1)
    (hmom : ∀ t ∈ terms, 0 ≤ moment t.2 xs)
    (hzero : moment (constraintSum terms) xs = 0) :
    ∀ t ∈ terms, t.1 * moment t.2 xs = 0 := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨lam, g⟩ := t
    simp only [List.forall_mem_cons] at hlam hmom
    have hhead_nonneg : 0 ≤ lam * moment g xs :=
      OrderedRing.mul_nonneg hlam.1 hmom.1
    have htail_nonneg : 0 ≤ moment (constraintSum ts) xs :=
      constraint_moment_nonneg ts xs hlam.2 hmom.2
    have hfun : constraintSum ((lam, g) :: ts) =
        fun x => lam * g x + constraintSum ts x := by
      funext x
      simp [constraintSum]
    rw [hfun] at hzero
    rw [moment_add, moment_scale] at hzero
    have hsum : lam * moment g xs + moment (constraintSum ts) xs = 0 := hzero
    have hh : lam * moment g xs = 0 := by grind
    have ht : moment (constraintSum ts) xs = 0 := by grind
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hh
    · exact ih hlam.2 hmom.2 ht u hu

/-- Tightness of a dual majorant forces zero constraint expectation,
zero multiplier-weighted moment for every constraint, and zero mass
at every support point with positive majorant slack. -/
theorem dual_tightness_components (xs : List (K × K)) (cost poly : K → K)
    (terms : List (K × (K → K)))
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hpoint : ∀ z ∈ xs,
      cost z.1 + constraintSum terms z.1 ≤ poly z.1)
    (hlam : ∀ t ∈ terms, 0 ≤ t.1)
    (hmom : ∀ t ∈ terms, 0 ≤ moment t.2 xs)
    (heq : moment cost xs = moment poly xs) :
    moment (constraintSum terms) xs = 0 ∧
      (∀ t ∈ terms, t.1 * moment t.2 xs = 0) ∧
      (∀ z ∈ xs,
        z.2 * (poly z.1 - (cost z.1 + constraintSum terms z.1)) = 0) := by
  let slack : K → K := fun x =>
    poly x - (cost x + constraintSum terms x)
  have hnonSlack : 0 ≤ moment slack xs := by
    have h := moment_nonneg_le (fun _ => 0) slack xs hw
      (fun z hz => by dsimp [slack]; have := hpoint z hz; grind)
    rwa [moment_zero] at h
  have hpoly : poly = fun x =>
      (cost x + constraintSum terms x) + slack x := by
    funext x
    dsimp [slack]
    grind
  have hsumEq : moment poly xs =
      moment (fun x => cost x + constraintSum terms x) xs + moment slack xs := by
    rw [hpoly, moment_add]
  have hcomb : moment (fun x => cost x + constraintSum terms x) xs =
      moment cost xs + moment (constraintSum terms) xs :=
    moment_add cost (constraintSum terms) xs
  have hnonSum : 0 ≤ moment (constraintSum terms) xs :=
    constraint_moment_nonneg terms xs hlam hmom
  have hzeroSum : moment (constraintSum terms) xs = 0 := by
    rw [hcomb] at hsumEq
    grind
  have hzeroSlack : moment slack xs = 0 := by
    rw [hcomb] at hsumEq
    grind
  exact ⟨hzeroSum,
    constraint_moment_eq_zero terms xs hlam hmom hzeroSum,
    moment_zero_terms slack xs hw
      (fun z hz => by dsimp [slack]; have := hpoint z hz; grind) hzeroSlack⟩

/-- Under tight dual equality, nonzero mass forces contact and a
nonzero multiplier forces zero expectation. Cancelling the factors
from the preceding product identities removes the zero-mass and
zero-multiplier cases explicitly. -/
theorem dual_tightness_support (xs : List (K × K)) (cost poly : K → K)
    (terms : List (K × (K → K)))
    (hw : ∀ z ∈ xs, 0 ≤ z.2)
    (hpoint : ∀ z ∈ xs,
      cost z.1 + constraintSum terms z.1 ≤ poly z.1)
    (hlam : ∀ t ∈ terms, 0 ≤ t.1)
    (hmom : ∀ t ∈ terms, 0 ≤ moment t.2 xs)
    (heq : moment cost xs = moment poly xs) :
    moment (constraintSum terms) xs = 0 ∧
      (∀ t ∈ terms, t.1 ≠ 0 → moment t.2 xs = 0) ∧
      (∀ z ∈ xs, z.2 ≠ 0 →
        cost z.1 + constraintSum terms z.1 = poly z.1) := by
  obtain ⟨hsum, hmult, hweight⟩ := dual_tightness_components
    xs cost poly terms hw hpoint hlam hmom heq
  refine ⟨hsum, ?_, ?_⟩
  · intro t ht hne
    have h := hmult t ht
    grind
  · intro z hz hne
    have h := hweight z hz
    grind

end Goodman.MomentGap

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

end Goodman.MomentGap

import Init

namespace Inward23

abbrev V : Int := 19351404648857600000000000000
abbrev U : Int := 8894085385420800000000000000000
abbrev recordSq : Int := 7725327271241711616000000000000

/-- Cleared recurrence with delta = a/b. -/
def Step (a b p q : Int) : Prop :=
  b * (18*b-a) * (q-p) ≥ 4 * (b*b*p - ((20*b-a)*(20*b-a)-4*b*b)*V)

theorem noLargeNegative {p q r : Int} (hp : recordSq ≤ p)
    (h : Step 23 5 p q) (i : Step 7 9 q r) : U < r := by
  simp only [Step, recordSq, U, V] at *
  omega

theorem noLargePositive {p q : Int} (hp : recordSq ≤ p)
    (h : Step 6 1 p q) : U < q := by
  simp only [Step, recordSq, U, V] at *
  omega

theorem noTwoSevensAndThird {p q r s : Int} (hp : recordSq ≤ p)
    (h : Step 2 1 p q) (i : Step 2 1 q r) (j : Step 7 9 r s) : U < s := by
  simp only [Step, recordSq, U, V] at *
  omega

theorem noSevenAndThree {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 2 1 p q) (i : Step 7 9 q r) (j : Step 7 9 r s)
    (k : Step 7 9 s t) : U < t := by
  simp only [Step, recordSq, U, V] at *
  omega

theorem noFive {p q r s t u : Int} (hp : recordSq ≤ p)
    (h : Step 7 9 p q) (i : Step 7 9 q r) (j : Step 7 9 r s)
    (k : Step 7 9 s t) (l : Step 7 9 t u) : U < u := by
  simp only [Step, recordSq, U, V] at *
  omega

/-- First move when the squared half-sum norm is at least 53.
The smaller minor cap is cleared by multiplying through by 100. -/
def SmallMinorStep (p q : Int) : Prop :=
  100 * 35 * (18*35-53) * (q-p) ≥
    4 * (100*35*35*p - ((20*35-53)*(20*35-53)-4*35*35)*97*V)

theorem noHeavyPairInFour {p q r s t : Int} (hp : 399*V ≤ p)
    (h : Step 53 31 p q ∨ SmallMinorStep p q)
    (i : Step 7 9 q r) (j : Step 7 9 r s) (k : Step 7 9 s t) : U < t := by
  simp only [SmallMinorStep, Step, U, V] at *
  omega

def ReducedCap (a p q : Int) : Prop :=
  100 * 35 * (18*35-a) * (q-p) ≥
    4 * (100*35*35*p - ((20*35-a)*(20*35-a)-4*35*35)*97*V)

theorem disjointExclusion {p q r s t : Int} (hp : 399*V ≤ p)
    (h : Step 45 31 p q ∨ ReducedCap 45 p q)
    (i : Step 37 31 q r ∨ ReducedCap 37 q r)
    (j : Step 7 9 r s) (k : Step 7 9 s t) : U < t := by
  simp only [ReducedCap, Step, U, V] at *
  omega

def NormStep (n p q : Int) : Prop :=
  Step n 31 p q ∨ ReducedCap n p q

theorem threeLargePairs {p q r s t : Int} (hp : 399*V ≤ p)
    (h : NormStep 37 p q) (i : NormStep 37 q r)
    (j : NormStep 37 r s) (k : Step 7 9 s t) : U < t := by
  simp only [NormStep, ReducedCap, Step, U, V] at *
  omega

theorem fourNonsignPairs {p q r s t : Int} (hp : 399*V ≤ p)
    (h : NormStep 45 p q) (i : NormStep 29 q r)
    (j : NormStep 29 r s) (k : NormStep 29 s t) : U < t := by
  simp only [NormStep, ReducedCap, Step, U, V] at *
  omega

def SharpStep (n p q : Int) : Prop :=
  Step (2*n) 61 p q ∨ ReducedCap n p q

theorem oneHeavyTwoMedium {p q r s t : Int} (hp : 399*V ≤ p)
    (h : SharpStep 45 p q) (i : SharpStep 29 q r)
    (j : SharpStep 29 r s) (k : Step 7 9 s t) : U < t := by
  simp only [SharpStep, ReducedCap, Step, U, V] at *
  omega

theorem twoLargeTwoMedium {p q r s t : Int} (hp : 399*V ≤ p)
    (h : SharpStep 37 p q) (i : SharpStep 37 q r)
    (j : SharpStep 29 r s) (k : SharpStep 29 s t) : U < t := by
  simp only [SharpStep, ReducedCap, Step, U, V] at *
  omega

def RecordStep (n p q : Int) : Prop :=
  Step (5*n) 152 p q ∨
  1000 * 35 * (18*35-n) * (q-p) ≥
    4 * (1000*35*35*p - ((20*35-n)*(20*35-n)-4*35*35)*971*V)

theorem twoLargeOneMedium {p q r s t : Int} (hp : recordSq ≤ p)
    (h : RecordStep 37 p q) (i : RecordStep 37 q r)
    (j : RecordStep 29 r s) (k : Step 7 9 s t) : U < t := by
  simp only [RecordStep, Step, recordSq, U, V] at *
  omega

theorem heavyForcesSigns {p q r s t : Int} (hp : recordSq ≤ p)
    (h : RecordStep 45 p q) (i : RecordStep 29 q r)
    (j : Step 21 25 r s) (k : Step 21 25 s t) : U < t := by
  simp only [RecordStep, Step, recordSq, U, V] at *
  omega

theorem noTwoLarge {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 37 30 p q) (i : Step 37 30 q r)
    (j : Step 6 7 r s) (k : Step 6 7 s t) : U < t := by
  simp only [Step, recordSq, U, V] at *
  omega

theorem noHeavy {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 3 2 p q) (i : Step 210 241 q r)
    (j : Step 210 241 r s) (k : Step 210 241 s t) : U < t := by
  simp only [Step, recordSq, U, V] at *
  omega

/-- A third vertex joined by two exceptional entries contributes
25 instead of one unit to the squared half-sum norm. -/
theorem triangleImpossible {rest : Nat} (odd : 20 ≤ rest)
    (small : rest + 25 ≤ 37) : False := by omega

/-- Half-sum at a shared endpoint before and after the inward move.
A pair of norm 37 must drop below 37 on the second step. -/
theorem leafLink {link rest : Int} (ordinary : link = -1 ∨ link = 3)
    (before : 4*rest + (link-5)*(link-5) = 4*37)
    (after : 4*rest + (link-1)*(link-1) < 4*37) :
    link = -1 ∧ rest = 28 := by
  rcases ordinary with h | h <;> subst link <;> omega

theorem largeStarSize {leaves rest : Nat} (odd : 21 ≤ leaves + rest)
    (small : 9*leaves + rest ≤ 37) : leaves ≤ 2 := by omega

theorem noLargeTwoMedium {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 296 227 p q) (i : Step 116 115 q r)
    (j : Step 116 115 r s) (k : Step 210 241 s t) : U < t := by
  simp only [Step, recordSq, U, V] at *
  omega

/-- At most one of three earlier moves can consume the unique
non-sign coordinate of a norm-29 half-sum. -/
theorem twoSafeMoves {a b c rest : Nat}
    (odd : 18 ≤ rest) (positive : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c)
    (gap : (a = 1 ∨ 9 ≤ a) ∧ (b = 1 ∨ 9 ≤ b) ∧ (c = 1 ∨ 9 ≤ c))
    (norm : a+b+c+rest = 29) :
    (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) := by
  omega

theorem threeLargeForceSign {p q r s t : Int} {norm : Nat}
    (hp : recordSq ≤ p) (cap : t ≤ U)
    (large : Step 296 227 p q) (next : Step 116 115 q r)
    (ordinary : Step 210 241 s t)
    (choices : norm = 21 ∨ norm = 29)
    (safe : norm = 29 → Step 116 115 r s) : norm = 21 := by
  rcases choices with h | h
  · exact h
  · exact False.elim ((Int.not_lt_of_ge cap)
      (noLargeTwoMedium hp large next (safe h) ordinary))

theorem tiltedExclusion {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 13507 10000 p q) (i : Step 10568 10000 q r)
    (j : Step 210 241 r s) (k : Step 210 241 s t) : U < t := by
  simp only [Step, recordSq, U, V] at *
  omega

theorem afterLarge {before after loss : Nat}
    (index : before = after+loss) (single : loss ≤ 1)
    (sign : after = 0) : before ≤ 1 := by omega

theorem fourMediumFloor {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 10568 10000 p q) (i : Step 10568 10000 q r)
    (j : Step 10568 10000 r s) (k : Step 10568 10000 s t) :
    45842*V < 100*t := by
  simp only [Step, recordSq, V] at *
  omega

/-- Cleared average inequality at b=8/23. -/
theorem bothClonesHigh {p x y : Int} (floor : 45842*V < 100*p)
    (avg : 23*452*(x+y) ≥ 2*23*460*p - 2*160*452*V)
    (hx : x ≤ U) (hy : y ≤ U) : 459*V < x ∧ 459*V < y := by
  simp only [U, V] at *
  omega

theorem largeFirstFloor {p q r s t : Int} (hp : recordSq ≤ p)
    (h : Step 13507 10000 p q) (i : Step 210 241 q r)
    (j : Step 210 241 r s) (k : Step 210 241 s t) :
    45691*V < 100*t := by
  simp only [Step, recordSq, V] at *
  omega

/-- At two mismatches b ≥ 8/13. -/
theorem twoMismatchFloor {p x y : Int} (floor : 45691*V < 100*p)
    (avg : 13*252*(x+y) ≥ 2*13*260*p - 2*160*252*V)
    (hx : x ≤ U) (hy : y ≤ U) :
    45842*V < 100*x ∧ 45842*V < 100*y := by
  simp only [U, V] at *
  omega

/-- At least three differences give b ≥ 24/29. -/
theorem noThreeMismatch {p x y : Int} (floor : 45691*V < 100*p)
    (avg : 29*556*(x+y) ≥ 2*29*580*p - 2*480*556*V)
    (hx : x ≤ U) (hy : y ≤ U) : False := by
  simp only [U, V] at *
  omega

/-- Each positive edge has at most one external profile discrepancy. -/
def singleDifference {T : Type} (E : T → T → Prop) :=
  ∀ a b c d, E a b → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    E a c → ¬ E b c → c ≠ d → (E a d ↔ E b d)

/-- The middle vertex of an induced path has a closed neighborhood
in which every external neighbor sees both endpoints. -/
theorem pathNeighbors {T : Type} {E : T → T → Prop}
    (one : singleDifference E) {a b c d : T}
    (ba : E b a) (bc : E b c) (ac : ¬ E a c) (ca : ¬ E c a)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) :
    (E b d ↔ E a d) ∧ (E b d ↔ E c d) :=
  ⟨one b a c d ba cb (Ne.symm ne) db da bc ac (Ne.symm dc),
   one b c a d bc ab ne db dc ba ca (Ne.symm da)⟩

/-- Every external neighbor of the middle vertex has the same
external profile as the middle vertex. -/
theorem pathTwins {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a b c d e : T} (ba : E b a) (bc : E b c) (ac : ¬ E a c)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) (bd : E b d)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d) :
    E b e ↔ E d e := by
  have ca : ¬ E c a := fun h => ac (sym _ _ h)
  have hd := pathNeighbors one ba bc ac ca ab cb ne da db dc
  have he := pathNeighbors one ba bc ac ca ab cb ne ea eb ec
  have h := one d a c e (sym _ _ (hd.1.mp bd)) (Ne.symm dc) (Ne.symm ne)
    ed ea (sym _ _ (hd.2.mp bd)) ac (Ne.symm ec)
  exact he.1.trans h.symm

/-- Outside the middle vertex, the induced path component is complete
except for its two endpoints. This also rules out edges leaving it. -/
theorem pathComponent {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a b c d e : T} (ba : E b a) (bc : E b c) (ac : ¬ E a c)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c)
    (db : d ≠ b) (bd : E b d) (eb : e ≠ b) (ed : e ≠ d) :
    E d e ↔ E b e ∧ ¬ (d = a ∧ e = c) ∧ ¬ (d = c ∧ e = a) := by
  have ca : ¬ E c a := fun h => ac (sym _ _ h)
  by_cases da : d = a
  · subst d
    by_cases ec : e = c
    · subst e; simp [ac]
    have h := pathNeighbors one ba bc ac ca ab cb ne ed eb ec
    simp [h.1.symm, ec, ne]
  by_cases dc : d = c
  · subst d
    by_cases ea : e = a
    · subst e; simp [ca]
    have h := pathNeighbors one ba bc ac ca ab cb ne ea eb ed
    simp [h.2.symm, ea, da]
  have h := pathNeighbors one ba bc ac ca ab cb ne da db dc
  by_cases ea : e = a
  · subst e; simp [sym _ _ (h.1.mp bd), ba, da, dc]
  by_cases ec : e = c
  · subst e; simp [sym _ _ (h.2.mp bd), bc, da, dc]
  simp [da, dc, pathTwins one sym ba bc ac ab cb ne da db dc bd ea eb ec ed]

inductive Reach {T : Type} (E : T → T → Prop) (b : T) : T → Prop where
  | start : Reach E b b
  | step {d e} : Reach E b d → E d e → Reach E b e

theorem pathReach {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a b c e : T} (ba : E b a) (bc : E b c) (ac : ¬ E a c)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c) :
    Reach E b e ↔ e = b ∨ E b e := by
  constructor
  · intro h
    induction h with
    | start => exact .inl rfl
    | @step d e _ edge ih =>
      by_cases eb : e = b
      · exact .inl eb
      by_cases ed : e = d
      · subst e; exact ih
      by_cases db : d = b
      · subst d; exact .inr edge
      have bd := ih.resolve_left db
      exact .inr (((pathComponent one sym ba bc ac ab cb ne db bd eb ed).mp edge).1)
  · rintro (rfl | h)
    · exact .start
    · exact .step .start h

/-- The endpoints of an induced path form the only missing pair
in its entire connected component. -/
theorem uniqueGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a b c d e : T} (ba : E b a) (bc : E b c) (ac : ¬ E a c)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c)
    (rd : Reach E b d) (re : Reach E b e) (ed : e ≠ d) :
    ¬ E d e ↔ (d = a ∧ e = c) ∨ (d = c ∧ e = a) := by
  have hd := (pathReach one sym ba bc ac ab cb ne).mp rd
  have he := (pathReach one sym ba bc ac ab cb ne).mp re
  by_cases db : d = b
  · subst d
    simp [he.resolve_left ed, Ne.symm ab, Ne.symm cb]
  by_cases eb : e = b
  · subst e
    simp [sym _ _ (hd.resolve_left db), Ne.symm ab, Ne.symm cb]
  rw [pathComponent one sym ba bc ac ab cb ne db (hd.resolve_left db) eb ed]
  have be := he.resolve_left eb
  constructor
  · intro h
    by_cases p : d = a ∧ e = c
    · exact .inl p
    exact .inr (Classical.byContradiction fun q => h ⟨be,p,q⟩)
  · rintro (h | h) k
    · exact k.2.1 h
    · exact k.2.2 h

/-- Deleting either endpoint of the gap leaves a clique. -/
theorem deleteGapEndpoint {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a b c d e : T} (ba : E b a) (bc : E b c) (ac : ¬ E a c)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c)
    (rd : Reach E b d) (re : Reach E b e) (ed : e ≠ d)
    (keep : (d ≠ a ∧ e ≠ a) ∨ (d ≠ c ∧ e ≠ c)) : E d e := by
  apply Classical.byContradiction
  intro missing
  have gap := (uniqueGap one sym ba bc ac ab cb ne rd re ed).mp missing
  rcases gap with ⟨da,ec⟩ | ⟨dc,ea⟩
  · exact keep.elim (fun h => h.1 da) (fun h => h.2 ec)
  · exact keep.elim (fun h => h.2 ea) (fun h => h.1 dc)

/-- Two missing pairs in one path component must coincide as unordered pairs. -/
theorem sameGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a b c d e f g : T} (ba : E b a) (bc : E b c) (ac : ¬ E a c)
    (ab : a ≠ b) (cb : c ≠ b) (ne : a ≠ c)
    (rd : Reach E b d) (re : Reach E b e) (ed : e ≠ d) (de : ¬ E d e)
    (rf : Reach E b f) (rg : Reach E b g) (gf : g ≠ f) (fg : ¬ E f g) :
    (d = f ∧ e = g) ∨ (d = g ∧ e = f) := by
  have h := (uniqueGap one sym ba bc ac ab cb ne rd re ed).mp de
  have k := (uniqueGap one sym ba bc ac ab cb ne rf rg gf).mp fg
  rcases h with ⟨ rfl, rfl ⟩ | ⟨ rfl, rfl ⟩ <;>
    rcases k with ⟨ rfl, rfl ⟩ | ⟨ rfl, rfl ⟩ <;> simp

theorem reachChain {T : Type} {E : T → T → Prop} {a b c : T}
    (h : Reach E a b) (k : Reach E b c) : Reach E a c := by
  induction k with
  | start => exact h
  | step _ edge ih => exact .step ih edge

/-- A reachable nonneighbor forces a length-two path from the source. -/
theorem gapPath {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a c : T} (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c) :
    ∃ b, E b a ∧ E b c ∧ a ≠ b ∧ c ≠ b := by
  induction h with
  | start => exact False.elim (ne rfl)
  | @step d e _ edge ih =>
    by_cases ad : a = d
    · subst d; exact False.elim (ac edge)
    by_cases direct : E a d
    · have ed : e ≠ d := fun eq => ac (eq.symm ▸ direct)
      exact ⟨d,sym _ _ direct,edge,ad,ed⟩
    obtain ⟨b,ba,bd,ab,db⟩ := ih ad direct
    have re : Reach E b e := .step (.step .start bd) edge
    have gap := (uniqueGap one sym ba bd direct ab db ad
      (.step .start ba) re (Ne.symm ne)).mp ac
    rcases gap with ⟨_,eq⟩ | ⟨eq,_⟩
    · subst e; exact ⟨b,ba,bd,ab,db⟩
    · exact False.elim (ad eq)

/-- Every connected component has at most one missing unordered pair. -/
theorem componentGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a c d e : T} (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (rd : Reach E a d) (re : Reach E a e) (ed : e ≠ d) :
    ¬ E d e ↔ (d = a ∧ e = c) ∨ (d = c ∧ e = a) := by
  obtain ⟨b,ba,bc,ab,cb⟩ := gapPath one sym h ne ac
  have root : Reach E b a := .step .start ba
  exact uniqueGap one sym ba bc ac ab cb ne (reachChain root rd) (reachChain root re) ed

/-- Local profile discrepancies characterize components missing at most one edge. -/
theorem singleDifferenceIff {T : Type} {E : T → T → Prop}
    (sym : ∀ x y, E x y → E y x) :
    singleDifference E ↔
      ∀ a c d e, Reach E a c → a ≠ c → ¬ E a c →
        Reach E a d → Reach E a e → e ≠ d → ¬ E d e →
        (d = a ∧ e = c) ∨ (d = c ∧ e = a) := by
  constructor
  · intro one a c d e h ne ac rd re ed de
    exact (componentGap one sym h ne ac rd re ed).mp de
  · intro gaps a b c d ab ca cb da db ac bc cd
    have ra : Reach E b a := .step .start (sym a b ab)
    have rc : Reach E b c := .step ra ac
    constructor
    · intro ad
      apply Classical.byContradiction
      intro bd
      have h := gaps b c b d rc (Ne.symm cb) bc .start (.step ra ad) db bd
      exact h.elim (fun p => cd p.2.symm) (fun p => cb p.1.symm)
    · intro bd
      apply Classical.byContradiction
      intro ad
      have h := gaps b c a d rc (Ne.symm cb) bc ra (.step .start bd) da ad
      exact h.elim (fun p => cd p.2.symm) (fun p => ca p.1.symm)

theorem reachReverse {T : Type} {E : T → T → Prop}
    (sym : ∀ x y, E x y → E y x) {a b : T} (r : Reach E a b) : Reach E b a := by
  induction r with
  | start => exact .start
  | step _ edge ih => exact reachChain (.step .start (sym _ _ edge)) ih

/-- An arbitrary root suffices to recognize both missing pairs. -/
theorem rootedGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {r a c d e : T} (ra : Reach E r a) (rc : Reach E r c)
    (rd : Reach E r d) (re : Reach E r e)
    (ne : a ≠ c) (ac : ¬ E a c) (ed : e ≠ d) :
    ¬ E d e ↔ (d = a ∧ e = c) ∨ (d = c ∧ e = a) := by
  have ar := reachReverse sym ra
  exact componentGap one sym (reachChain ar rc) ne ac
    (reachChain ar rd) (reachChain ar re) ed

/-- Every vertex other than the two gap endpoints is universal
within the component. -/
theorem gapUniversal {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {r a c d : T} (ra : Reach E r a) (rc : Reach E r c)
    (rd : Reach E r d) (ne : a ≠ c) (ac : ¬ E a c) :
    (∀ e, Reach E r e → e ≠ d → E d e) ↔ d ≠ a ∧ d ≠ c := by
  constructor
  · intro h
    constructor
    · intro eq
      subst d
      exact ac (h c rc (Ne.symm ne))
    · intro eq
      subst d
      exact ac (sym _ _ (h a ra ne))
  · rintro ⟨da,dc⟩ e re ed
    apply Classical.byContradiction
    intro missing
    have gap := (rootedGap one sym ra rc rd re ne ac ed).mp missing
    exact gap.elim (fun h => da h.1) (fun h => dc h.1)

/-- The profile condition survives every principal submatrix. -/
theorem inducedProfiles {T S : Type} {E : T → T → Prop}
    (one : singleDifference E) (f : S → T) (inj : Function.Injective f) :
    singleDifference (fun a b => E (f a) (f b)) := by
  intro a b c d ab ca cb da db ac bc cd
  exact one _ _ _ _ ab (fun h => ca (inj h)) (fun h => cb (inj h))
    (fun h => da (inj h)) (fun h => db (inj h)) ac bc (fun h => cd (inj h))

/-- Reachability in the positive graph needs at most two edges. -/
theorem reachTwo {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x) (a c : T) :
    Reach E a c ↔ a = c ∨ E a c ∨ ∃ b, E a b ∧ E b c := by
  constructor
  · intro h
    by_cases ne : a = c
    · exact .inl ne
    by_cases ac : E a c
    · exact .inr (.inl ac)
    obtain ⟨b,ba,bc,_⟩ := gapPath one sym h ne ac
    exact .inr (.inr ⟨b,sym _ _ ba,bc⟩)
  · rintro (rfl | edge | ⟨b,ab,bc⟩)
    · exact .start
    · exact .step .start edge
    · exact .step (.step .start ab) bc

/-- A missing pair in a component has identical external neighborhoods.
This also covers vertices outside the component. -/
theorem gapTwins {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a c d : T} (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (da : d ≠ a) (dc : d ≠ c) : E a d ↔ E c d := by
  constructor
  · intro ad
    apply Classical.byContradiction
    intro cd
    have gap := (componentGap one sym h ne ac h (.step .start ad) dc).mp cd
    exact gap.elim (fun p => ne p.1.symm) (fun p => da p.2)
  · intro cd
    apply Classical.byContradiction
    intro ad
    have gap := (componentGap one sym h ne ac .start (.step h cd) da).mp ad
    exact gap.elim (fun p => dc p.2) (fun p => ne p.1)

/-- The gap endpoints have equal open neighborhoods in a loopless graph. -/
theorem gapNeighborhood {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T} (h : Reach E a c)
    (ac : ¬ E a c) : E a = E c := by
  funext d
  apply propext
  by_cases ne : a = c
  · rw [ne]
  by_cases da : d = a
  · subst d
    exact iff_of_false (simple a) (fun ca => ac (sym _ _ ca))
  by_cases dc : d = c
  · subst d
    exact iff_of_false ac (simple c)
  exact gapTwins one sym h ne ac da dc

theorem gapNeighborhoodIff {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T} (h : Reach E a c) :
    E a = E c ↔ ¬ E a c := by
  constructor
  · intro eq
    rw [eq]
    exact simple c
  · exact gapNeighborhood one sym simple h

/-- In a nontrivial component each open neighborhood has at most
two representatives. -/
theorem neighborhoodMultiplicity {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T} (ab : E a b)
    (ca : E c = E a) (da : E d = E a) (ne : a ≠ c) : d = a ∨ d = c := by
  by_cases same : d = a
  · exact .inl same
  have cb : E c b := by rw [ca]; exact ab
  have db : E d b := by rw [da]; exact ab
  have rc : Reach E a c := .step (.step .start ab) (sym _ _ cb)
  have rd : Reach E a d := .step (.step .start ab) (sym _ _ db)
  have ac := (gapNeighborhoodIff one sym simple rc).mp ca.symm
  have ad := (gapNeighborhoodIff one sym simple rd).mp da.symm
  have h := (componentGap one sym rc ne ac .start rd same).mp ad
  exact h.elim (fun p => .inr p.2) (fun p => .inl p.2)

/-- A connected component is complete exactly when its open
neighborhood map distinguishes all its vertices. -/
theorem cliqueIffSeparated {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (r : T) :
    (∀ a b, Reach E r a → Reach E r b → a ≠ b → E a b) ↔
    (∀ a b, Reach E r a → Reach E r b → E a = E b → a = b) := by
  constructor
  · intro h a b ra rb eq
    apply Classical.byContradiction
    intro ne
    have edge := h a b ra rb ne
    rw [eq] at edge
    exact simple b edge
  · intro h a b ra rb ne
    apply Classical.byContradiction
    intro missing
    exact ne (h a b ra rb (gapNeighborhood one sym simple
      (reachChain (reachReverse sym ra) rb) missing))

/-- The component modulo equality of open neighborhoods is complete. -/
theorem quotientAdjacency {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b : T} :
    E a b ↔ Reach E a b ∧ E a ≠ E b := by
  constructor
  · intro ab
    refine ⟨.step .start ab, ?_⟩
    intro eq
    rw [eq] at ab
    exact simple b ab
  · rintro ⟨h,ne⟩
    exact Classical.byContradiction (fun missing =>
      ne (gapNeighborhood one sym simple h missing))

/-- In a component with a gap, every other vertex is a common
neighbor of its endpoints, and no outside vertex is one. -/
theorem gapCommon {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T} (h : Reach E a c)
    (ne : a ≠ c) (ac : ¬ E a c) (d : T) :
    E a d ∧ E c d ↔ Reach E a d ∧ d ≠ a ∧ d ≠ c := by
  constructor
  · rintro ⟨ad,cd⟩
    exact ⟨.step .start ad,fun e => simple a (e ▸ ad),fun e => simple c (e ▸ cd)⟩
  · rintro ⟨rd,da,dc⟩
    have ad : E a d := by
      apply Classical.byContradiction
      intro missing
      have gap := (componentGap one sym h ne ac .start rd da).mp missing
      exact gap.elim (fun p => dc p.2) (fun p => ne p.1)
    exact ⟨ad,(gapTwins one sym h ne ac da dc).mp ad⟩

/-- The common neighborhood of a missing pair is a clique. -/
theorem commonClique {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c d e : T}
    (ne : a ≠ c) (ac : ¬ E a c) (ad : E a d) (cd : E c d)
    (ae : E a e) (ce : E c e) (ed : e ≠ d) : E d e := by
  have h : Reach E a c := .step (.step .start ad) (sym _ _ cd)
  obtain ⟨rd,da,dc⟩ := (gapCommon one sym simple h ne ac d).mp ⟨ad,cd⟩
  obtain ⟨re,_⟩ := (gapCommon one sym simple h ne ac e).mp ⟨ae,ce⟩
  exact (gapUniversal one sym .start h rd ne ac).mpr ⟨da,dc⟩ e re ed

/-- Every external vertex sees both gap endpoints or neither. Thus
a gap induces no path of length three starting at one endpoint
and leaving its component through a common neighbor. -/
theorem gapClosure {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c d e : T}
    (ne : a ≠ c) (ac : ¬ E a c) (ad : E a d) (cd : E c d)
    (ea : e ≠ a) (ec : e ≠ c) (ed : e ≠ d) :
    E d e ↔ E a e ∧ E c e := by
  have h : Reach E a c := .step (.step .start ad) (sym _ _ cd)
  constructor
  · intro de
    exact (gapCommon one sym simple h ne ac e).mpr ⟨.step (.step .start ad) de,ea,ec⟩
  · rintro ⟨ae,ce⟩
    exact commonClique one sym simple ne ac ad cd ae ce ed

/-- Every common neighbor of the missing endpoints has a closed
neighborhood exactly equal to their component. -/
theorem gapHub {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c d : T}
    (ne : a ≠ c) (ac : ¬ E a c) (ad : E a d) (cd : E c d) (e : T) :
    Reach E a e ↔ e = d ∨ E d e := by
  have h : Reach E a c := .step (.step .start ad) (sym _ _ cd)
  obtain ⟨rd,da,dc⟩ := (gapCommon one sym simple h ne ac d).mp ⟨ad,cd⟩
  constructor
  · intro re
    by_cases ed : e = d
    · exact .inl ed
    exact .inr ((gapUniversal one sym .start h rd ne ac).mpr ⟨da,dc⟩ e re ed)
  · rintro (rfl | de)
    · exact rd
    · exact .step rd de

/-- Gap endpoints can be exchanged without changing any adjacency. -/
theorem gapSwap {T : Type} [DecidableEq T] {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T} (h : Reach E a c)
    (ac : ¬ E a c) (x y : T) :
    let swap := fun z => if z = a then c else if z = c then a else z
    E (swap x) (swap y) ↔ E x y := by
  intro swap
  have eq := gapNeighborhood one sym simple h ac
  have fixed : ∀ z, E (swap z) = E z := by
    intro z
    unfold swap
    split
    · subst z; exact eq.symm
    split
    · subst z; exact eq
    · rfl
  rw [fixed x]
  constructor
  · intro edge
    have rev := sym _ _ edge
    rw [fixed y] at rev
    exact sym _ _ rev
  · intro edge
    apply sym
    rw [fixed y]
    exact sym _ _ edge

/-- A component containing a gap has at most one repeated adjacency row. -/
theorem repeatedRow {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c x y : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (rx : Reach E a x) (ry : Reach E a y) (xy : x ≠ y) :
    E x = E y ↔ (x = a ∧ y = c) ∨ (x = c ∧ y = a) := by
  constructor
  · intro eq
    apply (componentGap one sym h ne ac rx ry (Ne.symm xy)).mp
    rw [eq]
    exact simple y
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact gapNeighborhood one sym simple h ac
    · exact (gapNeighborhood one sym simple h ac).symm

/-- Deleting one endpoint of a gap leaves a clique in its component. -/
theorem deleteGapClique {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c x y : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (rx : Reach E a x) (ry : Reach E a y) (xa : x ≠ a) (ya : y ≠ a) :
    E x y ↔ x ≠ y := by
  constructor
  · rintro edge rfl
    exact simple _ edge
  · intro xy
    apply (quotientAdjacency one sym simple).mpr
    refine ⟨reachChain (reachReverse sym rx) ry, ?_⟩
    intro eq
    exact ((repeatedRow one sym simple h ne ac rx ry xy).mp eq).elim
      (fun p => xa p.1) (fun p => ya p.2)

/-- In a component with a gap, every proper coloring separates all
distinct vertices except possibly the two gap endpoints. -/
theorem gapColoring {T C : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c) (f : T → C) :
    (∀ x y, Reach E a x → Reach E a y → E x y → f x ≠ f y) ↔
    (∀ x y, Reach E a x → Reach E a y → f x = f y →
      x = y ∨ (x = a ∧ y = c) ∨ (x = c ∧ y = a)) := by
  constructor
  · intro proper x y rx ry eq
    by_cases xy : x = y
    · exact .inl xy
    exact .inr ((componentGap one sym h ne ac rx ry (Ne.symm xy)).mp
      (fun edge => proper x y rx ry edge eq))
  · intro sep x y rx ry edge eq
    rcases sep x y rx ry eq with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact simple _ edge
    · exact ac edge
    · exact ac (sym _ _ edge)

/-- Folding a gap endpoint onto its twin preserves and reflects edges
and fixes every vertex in the remaining clique. -/
theorem gapFold {T : Type} [DecidableEq T] {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c) :
    let f := fun x => if x = a then c else x
    (∀ x, f (f x) = f x ∧ f x ≠ a) ∧ (∀ x y, E (f x) (f y) ↔ E x y) := by
  intro f
  have row : ∀ x, E (f x) = E x := by
    intro x
    unfold f
    split
    · subst x; exact (gapNeighborhood one sym simple h ac).symm
    · rfl
  constructor
  · intro x
    have out : f x ≠ a := by
      unfold f
      split
      · exact Ne.symm ne
      · assumption
    exact ⟨ite_eq_right out,out⟩
  · intro x y
    rw [row x]
    constructor
    · intro e
      have r := sym _ _ e
      rw [row y] at r
      exact sym _ _ r
    · intro e
      apply sym
      rw [row y]
      exact sym _ _ e

/-- The folded labels give an exact coloring of the component:
distinct labels are equivalent to adjacency. -/
theorem gapLabels {T : Type} [DecidableEq T] {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c x y : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (rx : Reach E a x) (ry : Reach E a y) :
    let f := fun z => if z = a then c else z
    E x y ↔ f x ≠ f y := by
  intro f
  obtain ⟨out,edges⟩ := gapFold one sym simple h ne ac
  have stay : ∀ z, Reach E a z → Reach E a (f z) := by
    intro z rz
    unfold f
    split
    · exact h
    · exact rz
  exact (edges x y).symm.trans (deleteGapClique one sym simple h ne ac
    (stay x rx) (stay y ry) (out x).2 (out y).2)

/-- A palette colors the component exactly when it admits distinct
colors for the vertices remaining after deletion of one gap endpoint. -/
theorem gapPalette {T C : Type} [DecidableEq T] {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c) :
    (∃ g : T → C, ∀ x y, Reach E a x → Reach E a y → E x y → g x ≠ g y) ↔
    (∃ g : T → C, ∀ x y, Reach E a x → Reach E a y →
      x ≠ a → y ≠ a → x ≠ y → g x ≠ g y) := by
  constructor
  · rintro ⟨g,proper⟩
    exact ⟨g,fun x y rx ry xa ya xy => proper x y rx ry
      ((deleteGapClique one sym simple h ne ac rx ry xa ya).mpr xy)⟩
  · rintro ⟨g,inj⟩
    let f := fun z => if z = a then c else z
    have stay : ∀ z, Reach E a z → Reach E a (f z) := by
      intro z rz
      unfold f
      split
      · exact h
      · exact rz
    have out := (gapFold one sym simple h ne ac).1
    refine ⟨fun z => g (f z),fun x y rx ry edge => ?_⟩
    exact inj _ _ (stay x rx) (stay y ry) (out x).2 (out y).2
      ((gapLabels one sym simple h ne ac rx ry).mp edge)

/-- A component is two-colorable exactly when it contains no triangle. -/
theorem binaryComponent {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (a : T) :
    (∃ g : T → Bool, ∀ x y, Reach E a x → Reach E a y → E x y → g x ≠ g y) ↔
      (∀ x y, E a x → E a y → ¬ E x y) := by
  constructor
  · rintro ⟨g,p⟩ x y ax ay xy
    have rx : Reach E a x := .step .start ax
    have ry : Reach E a y := .step .start ay
    have u := p a x .start rx ax
    have v := p a y .start ry ay
    have w := p x y rx ry xy
    cases h : g a <;> cases i : g x <;> cases j : g y <;> simp_all
  · intro free
    classical
    refine ⟨fun x => decide (E a x),?_⟩
    intro x y rx ry xy same
    have eq : E a x ↔ E a y := by simpa using same
    by_cases ax : E a x
    · exact free x y ax (eq.mp ax) xy
    have u := gapNeighborhood one sym simple rx ax
    have v := gapNeighborhood one sym simple ry (mt eq.mpr ax)
    exact ((quotientAdjacency one sym simple).mp xy).2 (u.symm.trans v)

/-- In a component with a missing pair, two colors suffice exactly
when the endpoints have at most one common neighbor. -/
theorem binaryGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c) :
    (∃ g : T → Bool, ∀ x y, Reach E a x → Reach E a y → E x y → g x ≠ g y) ↔
      (∀ x y, E a x → E c x → E a y → E c y → x = y) := by
  rw [binaryComponent one sym simple a]
  constructor
  · intro free x y ax cx ay cy
    apply Classical.byContradiction
    intro xy
    exact free x y ax ay (commonClique one sym simple ne ac ax cx ay cy (Ne.symm xy))
  · intro unique x y ax ay xy
    have eq := gapNeighborhood one sym simple h ac
    have e := unique x y ax (eq ▸ ax) ay (eq ▸ ay)
    subst y
    exact simple x xy

/-- A two-colorable component with a missing pair consists of exactly
the endpoints and one common neighbor. -/
theorem binaryGapVertices {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (colors : ∃ g : T → Bool, ∀ x y, Reach E a x → Reach E a y → E x y → g x ≠ g y) :
    ∃ b, E a b ∧ E c b ∧ ∀ x, Reach E a x ↔ x = a ∨ x = b ∨ x = c := by
  rcases (reachTwo one sym a c).mp h with eq | edge | ⟨b,ab,bc⟩
  · exact False.elim (ne eq)
  · exact False.elim (ac edge)
  have cb := sym _ _ bc
  refine ⟨b,ab,cb,?_⟩
  intro x
  constructor
  · intro rx
    by_cases xa : x = a
    · exact .inl xa
    by_cases xc : x = c
    · exact .inr (.inr xc)
    obtain ⟨ax,cx⟩ := (gapCommon one sym simple h ne ac x).mpr ⟨rx,xa,xc⟩
    exact .inr (.inl ((binaryGap one sym simple h ne ac).mp colors x b ax cx ab cb))
  · rintro (rfl | rfl | rfl)
    · exact .start
    · exact .step .start ab
    · exact h

/-- Every neighbor of a gap endpoint in a bipartite component is the
unique middle vertex of the three-vertex path. -/
theorem binaryGapLeaf {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a c : T}
    (h : Reach E a c) (ne : a ≠ c) (ac : ¬ E a c)
    (colors : ∃ g : T → Bool, ∀ x y, Reach E a x → Reach E a y → E x y → g x ≠ g y) :
    ∃ b, (∀ x, E a x ↔ x = b) ∧ (∀ x, E b x ↔ x = a ∨ x = c) := by
  obtain ⟨b,ab,cb,vertices⟩ := binaryGapVertices one sym simple h ne ac colors
  refine ⟨b,?_,?_⟩
  · intro x
    constructor
    · intro ax
      have cx := ax
      rw [gapNeighborhood one sym simple h ac] at cx
      exact (binaryGap one sym simple h ne ac).mp colors x b ax cx ab cb
    · rintro rfl
      exact ab
  · intro x
    constructor
    · intro bx
      rcases (vertices x).mp (.step (.step .start ab) bx) with eq | eq | eq
      · exact .inl eq
      · subst x; exact False.elim (simple b bx)
      · exact .inr eq
    · rintro (rfl | rfl)
      · exact sym _ _ ab
      · exact sym _ _ cb

/-- In a triangle-free profile graph every vertex has at most two
neighbors. Two distinct neighbors already exhaust its neighborhood. -/
theorem binaryDegree {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    {a b c : T} (ba : E b a) (bc : E b c) (ne : a ≠ c) :
    ∀ x, E b x ↔ x = a ∨ x = c := by
  have ab := sym _ _ ba
  have h : Reach E a c := .step (.step .start ab) bc
  have colors := (binaryComponent one sym simple a).mpr (free a)
  obtain ⟨d,leaf,center⟩ := binaryGapLeaf one sym simple h ne (free b a c ba bc) colors
  have eq := (leaf b).mp ab
  exact eq.symm ▸ center

/-- A triangle-free profile graph has no simple path of length three. -/
theorem binaryPath {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    {a b c d : T} (ab : E a b) (bc : E b c) (cd : E c d) :
    a = c ∨ b = d := by
  by_cases ne : a = c
  · exact .inl ne
  have h : Reach E a c := .step (.step .start ab) bc
  have ac := free b a c (sym _ _ ab) bc
  obtain ⟨z,leaf,_⟩ := binaryGapLeaf one sym simple h ne ac
    ((binaryComponent one sym simple a).mpr (free a))
  rw [← gapNeighborhood one sym simple h ac] at cd
  exact .inr (((leaf b).mp ab).trans ((leaf d).mp cd).symm)

/-- Every edge of a triangle-free profile graph has a leaf endpoint. -/
theorem binaryLeafEdge {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    {a b : T} (ab : E a b) :
    (∀ x, E a x → x = b) ∨ (∀ y, E b y → y = a) := by
  by_cases leaf : ∀ x, E a x → x = b
  · exact .inl leaf
  right
  intro y byy
  apply Classical.byContradiction
  intro ne
  apply leaf
  intro x ax
  exact (binaryPath one sym simple free (sym _ _ ax) ab byy).resolve_right (Ne.symm ne)

/-- In a triangle-free component every edge meets a single center. -/
theorem binaryCenter {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    {a b : T} (ab : E a b) :
    ∃ c, (c = a ∨ c = b) ∧ ∀ x y, Reach E a x → E x y → x = c ∨ y = c := by
  have star : ∀ u v, E u v → (∀ z, E u z → z = v) →
      ∀ x y, Reach E u x → E x y → x = v ∨ y = v := by
    intro u v uv leaf x y rx xy
    rcases (reachTwo one sym u x).mp rx with e | ux | ⟨z,uz,zx⟩
    · subst x; exact .inr (leaf y xy)
    · exact .inl (leaf x ux)
    · have zv := leaf z uz
      subst z
      rcases binaryPath one sym simple free uv zx xy with e | e
      · subst x; exact .inr (leaf y xy)
      · exact .inr e.symm
  rcases binaryLeafEdge one sym simple free ab with l | r
  · exact ⟨b,.inr rfl,star a b ab l⟩
  · exact ⟨a,.inl rfl,fun x y rx => star b a (sym _ _ ab) r x y
      (reachChain (.step .start (sym _ _ ab)) rx)⟩

/-- Any two edges of a triangle-free profile component intersect. -/
theorem binaryMatching {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    {a b x y : T} (ab : E a b) (rx : Reach E a x) (xy : E x y) :
    x = a ∨ x = b ∨ y = a ∨ y = b := by
  obtain ⟨c,h,star⟩ := binaryCenter one sym simple free ab
  have hit := star x y rx xy
  rcases h with rfl | rfl
  · exact hit.elim Or.inl (fun e => .inr (.inr (.inl e)))
  · exact hit.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inr e)))

/-- Every triangle-free component is covered by three vertices,
allowing repetitions for isolated vertices and isolated edges. -/
theorem binarySize {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    (a : T) : ∃ b c, ∀ x, Reach E a x → x = a ∨ x = b ∨ x = c := by
  by_cases gap : ∃ c, Reach E a c ∧ a ≠ c ∧ ¬ E a c
  · obtain ⟨c,h,ne,ac⟩ := gap
    obtain ⟨b,_,_,cover⟩ := binaryGapVertices one sym simple h ne ac
      ((binaryComponent one sym simple a).mpr (free a))
    exact ⟨b,c,fun x => (cover x).mp⟩
  have adj : ∀ x, Reach E a x → x ≠ a → E a x := by
    intro x rx ne
    exact Classical.byContradiction (fun miss => gap ⟨x,rx,Ne.symm ne,miss⟩)
  by_cases pair : ∃ b c, E a b ∧ E a c ∧ b ≠ c
  · obtain ⟨b,c,ab,ac,ne⟩ := pair
    refine ⟨b,c,?_⟩
    intro x rx
    by_cases e : x = a
    · exact .inl e
    exact .inr ((binaryDegree one sym simple free ab ac ne x).mp (adj x rx e))
  by_cases edge : ∃ b, E a b
  · obtain ⟨b,ab⟩ := edge
    refine ⟨b,b,?_⟩
    intro x rx
    by_cases e : x = a
    · exact .inl e
    exact .inr (.inl (Classical.byContradiction (fun ne => pair ⟨x,b,adj x rx e,ab,ne⟩)))
  exact ⟨a,a,fun x rx => .inl (Classical.byContradiction (fun ne => edge ⟨x,adj x rx ne⟩))⟩

/-- A component containing two incident edges is exactly the path
on their three endpoints in the triangle-free case. -/
theorem binaryFork {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) (free : ∀ x y z, E x y → E x z → ¬ E y z)
    {a b c : T} (ba : E b a) (bc : E b c) (ne : a ≠ c) (x : T) :
    Reach E b x ↔ x = a ∨ x = b ∨ x = c := by
  rw [reachTwo one sym]
  constructor
  · rintro (eq | edge | ⟨z,bz,zx⟩)
    · exact .inr (.inl eq.symm)
    · exact ((binaryDegree one sym simple free ba bc ne x).mp edge).elim
        Or.inl (fun e => .inr (.inr e))
    · rcases (binaryDegree one sym simple free ba bc ne z).mp bz with rfl | rfl
      · exact .inr (.inl ((binaryPath one sym simple free (sym _ _ bc) ba zx).resolve_left
          (Ne.symm ne)).symm)
      · exact .inr (.inl ((binaryPath one sym simple free (sym _ _ ba) bc zx).resolve_left ne).symm)
  · rintro (rfl | rfl | rfl)
    · exact .inr (.inl ba)
    · exact .inl rfl
    · exact .inr (.inl bc)

/-- Four distinct vertices in one component force a triangle somewhere
in the graph under the profile hypothesis. -/
theorem fourForceTriangle {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (rb : Reach E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ x y z, E x y ∧ E x z ∧ E y z := by
  apply Classical.byContradiction
  intro no
  have free : ∀ x y z, E x y → E x z → ¬ E y z :=
    fun x y z xy xz yz => no ⟨x,y,z,xy,xz,yz⟩
  obtain ⟨u,v,h⟩ := binarySize one sym simple free a
  have hb := (h b rb).resolve_left ba
  have hc := (h c rc).resolve_left ca
  have hd := (h d rd).resolve_left da
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> contradiction

/-- Among four distinct vertices in one component the root itself
belongs to a triangle on the given vertices. -/
theorem rootedFourTriangle {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (rb : Reach E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (E a b ∧ E a c ∧ E b c) ∨ (E a b ∧ E a d ∧ E b d) ∨
      (E a c ∧ E a d ∧ E c d) := by
  have missing : ∀ x y z, Reach E a x → Reach E a y → Reach E a z →
      x ≠ a → y ≠ a → z ≠ a → x ≠ y → x ≠ z → y ≠ z → ¬ E a x →
      E a y ∧ E a z ∧ E y z := by
    intro x y z rx ry rz xa ya za xy xz yz ax
    have p := (gapCommon one sym simple rx (Ne.symm xa) ax y).mpr ⟨ry,ya,Ne.symm xy⟩
    have q := (gapCommon one sym simple rx (Ne.symm xa) ax z).mpr ⟨rz,za,Ne.symm xz⟩
    exact ⟨p.1,q.1,commonClique one sym simple (Ne.symm xa) ax p.1 p.2 q.1 q.2 (Ne.symm yz)⟩
  by_cases ab : E a b
  · by_cases ac : E a c
    · by_cases edge : E b c
      · exact .inl ⟨ab,ac,edge⟩
      · have rbc := reachChain (reachReverse sym rb) rc
        have rbd := reachChain (reachReverse sym rb) rd
        have p := (gapCommon one sym simple rbc bc edge d).mpr ⟨rbd,Ne.symm bd,Ne.symm cd⟩
        by_cases ad : E a d
        · exact .inr (.inl ⟨ab,ad,p.1⟩)
        exact .inl (missing d b c rd rb rc da ba ca (Ne.symm bd) (Ne.symm cd) bc ad)
    · exact .inr (.inl (missing c b d rc rb rd ca ba da (Ne.symm bc) cd bd ac))
  · exact .inr (.inr (missing b c d rb rc rd ba ca da bc bd cd ab))

/-- With four distinct vertices in the component every edge lies
on a triangle using one of the other two vertices. -/
theorem edgeFourTriangle {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (ab : E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ca : c ≠ a) (da : d ≠ a) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (E a c ∧ E b c) ∨ (E a d ∧ E b d) := by
  have rb : Reach E a b := .step .start ab
  have ba : b ≠ a := by rintro rfl; exact simple _ ab
  by_cases ac : E a c
  · by_cases edge : E b c
    · exact .inl ⟨ac,edge⟩
    have back := reachReverse sym rb
    have p := (gapCommon one sym simple (reachChain back rc) bc edge d).mpr
      ⟨reachChain back rd,Ne.symm bd,Ne.symm cd⟩
    exact .inr ⟨commonClique one sym simple bc edge (sym _ _ ab) (sym _ _ ac)
      p.1 p.2 da,p.1⟩
  · have p := (gapCommon one sym simple rc (Ne.symm ca) ac d).mpr
      ⟨rd,da,Ne.symm cd⟩
    have q := (gapCommon one sym simple rc (Ne.symm ca) ac b).mpr ⟨rb,ba,bc⟩
    exact .inr ⟨p.1,commonClique one sym simple (Ne.symm ca) ac q.1 q.2
      p.1 p.2 (Ne.symm bd)⟩

/-- At least two of any three further vertices in the component
complete a given edge to a triangle. -/
theorem edgeFiveTriangles {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d e : T}
    (ab : E a b) (rc : Reach E a c) (rd : Reach E a d) (re : Reach E a e)
    (ca : c ≠ a) (da : d ≠ a) (ea : e ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    let p := fun x => E a x ∧ E b x
    (p c ∧ p d) ∨ (p c ∧ p e) ∨ (p d ∧ p e) := by
  intro p
  have h := edgeFourTriangle one sym simple ab rc rd ca da bc bd cd
  have k := edgeFourTriangle one sym simple ab rc re ca ea bc be ce
  have l := edgeFourTriangle one sym simple ab rd re da ea bd be de
  by_cases pc : p c
  · exact l.elim (fun pd => .inl ⟨pc,pd⟩) (fun pe => .inr (.inl ⟨pc,pe⟩))
  · exact .inr (.inr ⟨h.resolve_left pc,k.resolve_left pc⟩)

theorem fourMatching {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (rb : Reach E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (E a b ∧ E c d) ∨ (E a c ∧ E b d) := by
  by_cases ab : E a b
  · by_cases edge : E c d
    · exact .inl ⟨ab,edge⟩
    have back := reachReverse sym rc
    have h := gapCommon one sym simple (reachChain back rd) cd edge
    have x := (h a).mpr ⟨back,Ne.symm ca,Ne.symm da⟩
    have y := (h b).mpr ⟨reachChain back rb,bc,bd⟩
    exact .inr ⟨sym _ _ x.1,sym _ _ y.2⟩
  · have h := gapCommon one sym simple rb (Ne.symm ba) ab
    exact .inr ⟨((h c).mpr ⟨rc,ca,Ne.symm bc⟩).1,
      ((h d).mpr ⟨rd,da,Ne.symm bd⟩).2⟩

theorem twoFourMatchings {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (rb : Reach E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let x := E a b ∧ E c d
    let y := E a c ∧ E b d
    let z := E a d ∧ E b c
    (x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z) := by
  intro x y z
  have xy := fourMatching one sym simple rb rc rd ba ca da bc bd cd
  have xz : x ∨ z := by
    rcases fourMatching one sym simple rb rd rc ba da ca bd bc (Ne.symm cd) with h | h
    · exact .inl ⟨h.1,sym _ _ h.2⟩
    · exact .inr h
  have yz : y ∨ z := by
    rcases fourMatching one sym simple rc rd rb ca da ba cd (Ne.symm bc) (Ne.symm bd) with h | h
    · exact .inl ⟨h.1,sym _ _ h.2⟩
    · exact .inr ⟨h.1,sym _ _ h.2⟩
  by_cases hx : x
  · exact yz.elim (fun hy => .inl ⟨hx,hy⟩) (fun hz => .inr (.inl ⟨hx,hz⟩))
  · exact .inr (.inr ⟨xy.resolve_left hx,xz.resolve_left hx⟩)

theorem pathThroughAdjacentPair {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (rb : Reach E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    E b c → (E a b ∧ E b c ∧ E c d) ∨ (E a c ∧ E c b ∧ E b d) := by
  intro edge
  rcases fourMatching one sym simple rb rc rd ba ca da bc bd cd with h | h
  · exact .inl ⟨h.1,edge,h.2⟩
  · exact .inr ⟨h.1,sym _ _ edge,h.2⟩

theorem pathBetweenNonneighbors {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a b c d : T}
    (rb : Reach E a b) (rc : Reach E a c) (rd : Reach E a d)
    (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ¬ E a d → E a b ∧ E b c ∧ E c d := by
  intro missing
  have h := gapCommon one sym simple rd (Ne.symm da) missing
  have p := (h b).mpr ⟨rb,ba,bd⟩
  have q := (h c).mpr ⟨rc,ca,cd⟩
  exact ⟨p.1,commonClique one sym simple (Ne.symm da) missing p.1 p.2 q.1 q.2
    (Ne.symm bc),sym _ _ q.2⟩

/-- Every ordering of distinct interior vertices forms a clique
between the endpoints of a missing edge. -/
theorem gapInterior {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d) :
    xs.Pairwise E := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    refine .cons ?_ (ih rest (fun y h => inside y (List.mem_cons_of_mem _ h)))
    intro y hy
    have h := gapCommon one sym simple rd ad missing
    have p := (h x).mpr (inside x (by simp))
    have q := (h y).mpr (inside y (List.mem_cons_of_mem _ hy))
    exact commonClique one sym simple ad missing p.1 p.2 q.1 q.2
      (fun e => fresh (e ▸ hy))

theorem gapCliqueCover {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d) :
    (a::xs).Pairwise E ∧ (d::xs).Pairwise E := by
  have clique := gapInterior one sym simple rd ad missing xs distinct inside
  have both := fun x hx => (gapCommon one sym simple rd ad missing x).mpr (inside x hx)
  exact ⟨.cons (fun x hx => (both x hx).1) clique,
    .cons (fun x hx => (both x hx).2) clique⟩

theorem gapCliqueBoundary {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d) :
    ∀ y, Reach E a y → y ∉ a::xs →
      ((y::a::xs).Pairwise E ↔ y ≠ d) := by
  intro y ry fresh
  have ya : y ≠ a := fun e => fresh (by simp [e])
  have outside : y ∉ xs := fun h => fresh (List.mem_cons_of_mem _ h)
  constructor
  · intro h e
    have edge := (List.pairwise_cons.mp h).1 a (by simp)
    subst y
    exact missing (sym _ _ edge)
  · intro yd
    have h := gapCliqueCover one sym simple rd ad missing (y::xs)
      (List.nodup_cons.mpr ⟨outside,distinct⟩)
      (List.forall_mem_cons.mpr ⟨⟨ry,ya,yd⟩,inside⟩)
    obtain ⟨edges,tail⟩ := List.pairwise_cons.mp h.1
    refine .cons ?_ (gapCliqueCover one sym simple rd ad missing xs distinct inside).1
    exact List.forall_mem_cons.mpr ⟨sym _ _ (edges y (by simp)),(List.pairwise_cons.mp tail).1⟩

theorem gapMaximalClique {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d) :
    (∀ y, Reach E a y → y ∉ a::xs → ¬ (y::a::xs).Pairwise E) ↔
    (∀ y, Reach E a y → y ≠ a → y ≠ d → y ∈ xs) := by
  have boundary := gapCliqueBoundary one sym simple rd ad missing xs distinct inside
  constructor
  · intro maximal y ry ya yd
    apply Classical.byContradiction
    intro outside
    have fresh : y ∉ a::xs := fun h => (List.mem_cons.mp h).elim ya outside
    exact maximal y ry fresh ((boundary y ry fresh).mpr yd)
  · intro cover y ry fresh clique
    have ya : y ≠ a := fun e => fresh (by simp [e])
    exact fresh (List.mem_cons_of_mem _ (cover y ry ya ((boundary y ry fresh).mp clique)))

theorem gapMaximalMembership {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d)
    (maximal : ∀ y, Reach E a y → y ∉ a::xs → ¬ (y::a::xs).Pairwise E)
    (y : T) : y ∈ a::xs ↔ Reach E a y ∧ y ≠ d := by
  have cover := (gapMaximalClique one sym simple rd ad missing xs distinct inside).mp maximal
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | hy
    · exact ⟨reachChain rd (reachReverse sym rd),ad⟩
    · exact ⟨(inside y hy).1,(inside y hy).2.2⟩
  · rintro ⟨ry,yd⟩
    by_cases ya : y = a
    · exact List.mem_cons.mpr (.inl ya)
    · exact List.mem_cons.mpr (.inr (cover y ry ya yd))

theorem swapMaximalEndpoint {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d)
    (maximal : ∀ y, Reach E a y → y ∉ a::xs → ¬ (y::a::xs).Pairwise E) :
    (d::xs).Pairwise E ∧
      ∀ y, Reach E d y → y ∉ d::xs → ¬ (y::d::xs).Pairwise E := by
  have rev := reachReverse sym rd
  have back : ∀ x ∈ xs, Reach E d x ∧ x ≠ d ∧ x ≠ a := by
    intro x hx
    obtain ⟨r,p,q⟩ := inside x hx
    exact ⟨reachChain rev r,q,p⟩
  refine ⟨(gapCliqueCover one sym simple rd ad missing xs distinct inside).2,?_⟩
  apply (gapMaximalClique one sym simple rev (Ne.symm ad)
    (fun h => missing (sym _ _ h)) xs distinct back).mpr
  intro y ry yd ya
  exact (gapMaximalClique one sym simple rd ad missing xs distinct inside).mp
    maximal y (reachChain rd ry) ya yd

theorem componentAfterGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d)
    (maximal : ∀ y, Reach E a y → y ∉ a::xs → ¬ (y::a::xs).Pairwise E)
    (y : T) : Reach E a y ↔ y ∈ a::d::xs := by
  have mem := gapMaximalMembership one sym simple rd ad missing xs distinct inside maximal y
  constructor
  · intro ry
    by_cases h : y = d
    · simp [h]
    · have hy := mem.mpr ⟨ry,h⟩
      simp only [List.mem_cons] at hy ⊢
      exact hy.elim Or.inl (fun z => .inr (.inr z))
  · intro hy
    simp only [List.mem_cons] at hy
    rcases hy with h | h | h
    · exact (mem.mp (List.mem_cons.mpr (.inl h))).1
    · exact h.symm ▸ rd
    · exact (inside y h).1

theorem cliqueDichotomy {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d)
    (maximal : ∀ y, Reach E a y → y ∉ a::xs → ¬ (y::a::xs).Pairwise E)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y) :
    (∀ y ∈ ys, y ∈ a::xs) ∨ (∀ y ∈ ys, y ∈ d::xs) := by
  have exclude : ∀ zs : List T, zs.Pairwise E → a ∈ zs → d ∉ zs := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      intro h ha hd
      obtain ⟨edges,rest⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | tailA
      · exact missing (edges d ((List.mem_cons.mp hd).resolve_left (Ne.symm ad)))
      rcases List.mem_cons.mp hd with rfl | tailD
      · exact missing (sym _ _ (edges a tailA))
      exact ih rest tailA tailD
  by_cases ha : a ∈ ys
  · exact .inl (fun y hy => (gapMaximalMembership one sym simple rd ad missing xs
      distinct inside maximal y).mpr ⟨within y hy,fun e => exclude ys clique ha (e ▸ hy)⟩)
  · refine .inr ?_
    intro y hy
    have mem := (componentAfterGap one sym simple rd ad missing xs distinct inside
      maximal y).mp (within y hy)
    exact (List.mem_cons.mp mem).resolve_left (fun e => ha (e ▸ hy))

theorem maximalCliqueClassification {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d)
    (maximal : ∀ y, Reach E a y → y ∉ a::xs → ¬ (y::a::xs).Pairwise E)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E) :
    (∀ y, y ∈ ys ↔ y ∈ a::xs) ∨ (∀ y, y ∈ ys ↔ y ∈ d::xs) := by
  have edge : ∀ zs : List T, zs.Pairwise E → ∀ x ∈ zs, ∀ y ∈ zs, x ≠ y → E x y := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      intro h x hx y hy ne
      obtain ⟨p,q⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp hx with rfl | tx
      · exact p y ((List.mem_cons.mp hy).resolve_left (Ne.symm ne))
      rcases List.mem_cons.mp hy with rfl | ty
      · exact sym _ _ (p x tx)
      exact ih q x tx y ty ne
  have eq : ∀ zs : List T, zs.Pairwise E → (∀ x ∈ zs, Reach E a x) →
      (∀ x ∈ ys, x ∈ zs) → ∀ x, x ∈ ys ↔ x ∈ zs := by
    intro zs h r sub x
    refine ⟨sub x,fun hx => ?_⟩
    apply Classical.byContradiction
    intro fresh
    exact full x (r x hx) fresh (.cons (fun y hy =>
      edge zs h x hx y (sub y hy) (fun e => fresh (e ▸ hy))) clique)
  obtain ⟨p,q⟩ := gapCliqueCover one sym simple rd ad missing xs distinct inside
  have rest := fun x hx => (inside x hx).1
  exact (cliqueDichotomy one sym simple rd ad missing xs distinct inside maximal ys clique within).imp
    (eq _ p (List.forall_mem_cons.mpr ⟨reachChain rd (reachReverse sym rd),rest⟩))
    (eq _ q (List.forall_mem_cons.mpr ⟨rd,rest⟩))

theorem enumeratedGapCliques {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d) (xs : List T)
    (distinct : xs.Nodup)
    (inside : ∀ x ∈ xs, Reach E a x ∧ x ≠ a ∧ x ≠ d)
    (enumerates : ∀ y, Reach E a y → y ∈ a::d::xs)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E) :
    (∀ y, y ∈ ys ↔ y ∈ a::xs) ∨ (∀ y, y ∈ ys ↔ y ∈ d::xs) := by
  have cover : ∀ y, Reach E a y → y ≠ a → y ≠ d → y ∈ xs := by
    intro y ry ya yd
    exact (List.mem_cons.mp ((List.mem_cons.mp (enumerates y ry)).resolve_left ya)).resolve_left yd
  have h := (gapMaximalClique one sym simple rd ad missing xs distinct inside).mpr cover
  exact maximalCliqueClassification one sym simple rd ad missing xs distinct inside h
    ys clique within full

theorem gapUniversalInterior {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    (x : T) (rx : Reach E a x) (xa : x ≠ a) (xd : x ≠ d) : x ∈ ys := by
  apply Classical.byContradiction
  intro fresh
  apply full x rx fresh
  refine .cons ?_ clique
  intro y hy
  have h := gapCommon one sym simple rd ad missing
  have p := (h x).mpr ⟨rx,xa,xd⟩
  by_cases ya : y = a
  · exact ya.symm ▸ sym _ _ p.1
  by_cases yd : y = d
  · exact yd.symm ▸ sym _ _ p.2
  have q := (h y).mpr ⟨within y hy,ya,yd⟩
  exact commonClique one sym simple ad missing p.1 p.2 q.1 q.2
    (fun e => fresh (e ▸ hy))

theorem intrinsicGapCliques {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    : (∀ x, x ∈ ys ↔ Reach E a x ∧ x ≠ d) ∨
      (∀ x, x ∈ ys ↔ Reach E a x ∧ x ≠ a) := by
  have exclude : ∀ zs : List T, zs.Pairwise E → a ∈ zs → d ∉ zs := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      intro h ha hd
      obtain ⟨edges,rest⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | tailA
      · exact missing (edges d ((List.mem_cons.mp hd).resolve_left (Ne.symm ad)))
      rcases List.mem_cons.mp hd with rfl | tailD
      · exact missing (sym _ _ (edges a tailA))
      exact ih rest tailA tailD
  have interior := gapUniversalInterior one sym simple rd ad missing ys clique within full
  by_cases ha : a ∈ ys
  · left
    intro x
    refine ⟨fun hx => ⟨within x hx,fun e => exclude ys clique ha (e ▸ hx)⟩,?_⟩
    rintro ⟨rx,xd⟩
    by_cases xa : x = a
    · exact xa.symm ▸ ha
    exact interior x rx xa xd
  · have hd : d ∈ ys := by
      apply Classical.byContradiction
      intro fresh
      apply full d rd fresh
      refine .cons ?_ clique
      intro x hx
      exact ((gapCommon one sym simple rd ad missing x).mpr
        ⟨within x hx,fun e => ha (e ▸ hx),fun e => fresh (e ▸ hx)⟩).2
    right
    intro x
    refine ⟨fun hx => ⟨within x hx,fun e => ha (e ▸ hx)⟩,?_⟩
    rintro ⟨rx,xa⟩
    by_cases xd : x = d
    · exact xd.symm ▸ hd
    exact interior x rx xa xd

theorem intrinsicGapCliquesIff {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    : (∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    ↔ ((∀ x, x ∈ ys ↔ Reach E a x ∧ x ≠ d) ∨
      (∀ x, x ∈ ys ↔ Reach E a x ∧ x ≠ a)) := by
  constructor
  · exact intrinsicGapCliques one sym simple rd ad missing ys clique within
  intro shape x rx fresh larger
  have edges := (List.pairwise_cons.mp larger).1
  rcases shape with left | right
  · have xd : x = d := Classical.byContradiction fun ne => fresh ((left x).mpr ⟨rx,ne⟩)
    have ha := (left a).mpr ⟨reachChain rd (reachReverse sym rd),ad⟩
    subst x
    exact missing (sym _ _ (edges a ha))
  · have xa : x = a := Classical.byContradiction fun ne => fresh ((right x).mpr ⟨rx,ne⟩)
    have hd := (right d).mpr ⟨rd,Ne.symm ad⟩
    subst x
    exact missing (edges d hd)

theorem maximalGapOverlap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    (zs : List T) (other : zs.Pairwise E) (localZ : ∀ y ∈ zs, Reach E a y)
    (fullZ : ∀ y, Reach E a y → y ∉ zs → ¬ (y::zs).Pairwise E)
    (different : ¬ ∀ x, x ∈ ys ↔ x ∈ zs) :
    ∀ x, (x ∈ ys ∧ x ∈ zs ↔ Reach E a x ∧ x ≠ a ∧ x ≠ d) ∧
      (x ∈ ys ∨ x ∈ zs ↔ Reach E a x) := by
  have h := intrinsicGapCliques one sym simple rd ad missing ys clique within full
  have k := intrinsicGapCliques one sym simple rd ad missing zs other localZ fullZ
  intro x
  rcases h with p | p <;> rcases k with q | q
  · exact False.elim (different (fun t => (p t).trans (q t).symm))
  · rw [p x,q x]
    by_cases e : x = a
    · subst x; simp [ad]
    · simp [e]; exact fun r _ => r
  · rw [p x,q x]
    by_cases e : x = d
    · subst x; simp [Ne.symm ad]
    · simp [e]; exact fun r _ => r
  · exact False.elim (different (fun t => (p t).trans (q t).symm))

theorem recoverGap {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    (zs : List T) (other : zs.Pairwise E) (localZ : ∀ y ∈ zs, Reach E a y)
    (fullZ : ∀ y, Reach E a y → y ∉ zs → ¬ (y::zs).Pairwise E)
    (different : ¬ ∀ x, x ∈ ys ↔ x ∈ zs) :
    ∀ x, ((x ∈ ys ∧ x ∉ zs) ∨ (x ∈ zs ∧ x ∉ ys)) ↔ x = a ∨ x = d := by
  intro x
  obtain ⟨both,either⟩ := maximalGapOverlap one sym simple rd ad missing
    ys clique within full zs other localZ fullZ different x
  have ra := reachChain rd (reachReverse sym rd)
  by_cases xa : x = a
  · subst x
    have no := fun h => (both.mp h).2.1 rfl
    rcases either.mpr ra with h | h
    · exact iff_of_true (.inl ⟨h,fun k => no ⟨h,k⟩⟩) (.inl rfl)
    · exact iff_of_true (.inr ⟨h,fun k => no ⟨k,h⟩⟩) (.inl rfl)
  by_cases xd : x = d
  · subst x
    have no := fun h => (both.mp h).2.2 rfl
    rcases either.mpr rd with h | h
    · exact iff_of_true (.inl ⟨h,fun k => no ⟨h,k⟩⟩) (.inr rfl)
    · exact iff_of_true (.inr ⟨h,fun k => no ⟨k,h⟩⟩) (.inr rfl)
  constructor
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact False.elim (k (both.mpr ⟨within x h,xa,xd⟩).2)
    · exact False.elim (k (both.mpr ⟨localZ x h,xa,xd⟩).1)
  · intro h
    exact False.elim (h.elim xa xd)

theorem gapAdjacency {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    (zs : List T) (other : zs.Pairwise E) (localZ : ∀ y ∈ zs, Reach E a y)
    (fullZ : ∀ y, Reach E a y → y ∉ zs → ¬ (y::zs).Pairwise E)
    (different : ¬ ∀ x, x ∈ ys ↔ x ∈ zs) :
    ∀ x y, Reach E a x → Reach E a y → x ≠ y →
      (E x y ↔ (x ∈ ys ∧ y ∈ ys) ∨ (x ∈ zs ∧ y ∈ zs)) := by
  intro x y rx ry ne
  have h := intrinsicGapCliques one sym simple rd ad missing ys clique within full
  have k := intrinsicGapCliques one sym simple rd ad missing zs other localZ fullZ
  have gap := componentGap one sym rd ad missing rx ry (Ne.symm ne)
  have test : E x y ↔ (x ≠ d ∧ y ≠ d) ∨ (x ≠ a ∧ y ≠ a) := by
    constructor
    · intro e
      by_cases xd : x = d
      · exact .inr ⟨fun xa => ad (xa.symm.trans xd),fun ya => gap.mpr (.inr ⟨xd,ya⟩) e⟩
      by_cases yd : y = d
      · exact .inr ⟨fun xa => gap.mpr (.inl ⟨xa,yd⟩) e,fun ya => ad (ya.symm.trans yd)⟩
      exact .inl ⟨xd,yd⟩
    · intro t
      apply Classical.byContradiction
      intro absent
      rcases gap.mp absent with ⟨xa,yd⟩ | ⟨xd,ya⟩
      · exact t.elim (fun p => p.2 yd) (fun p => p.1 xa)
      · exact t.elim (fun p => p.1 xd) (fun p => p.2 ya)
  rcases h with p | p <;> rcases k with q | q
  · exact False.elim (different (fun t => (p t).trans (q t).symm))
  · simp only [p,q,rx,ry,true_and]
    exact test
  · simp only [p,q,rx,ry,true_and]
    exact test.trans or_comm
  · exact False.elim (different (fun t => (p t).trans (q t).symm))

/-- Every triple in a component spans at least two edges. -/
theorem componentTriple {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a x y z : T} (rx : Reach E a x) (ry : Reach E a y) (rz : Reach E a z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (E x y ∧ E x z) ∨ (E x y ∧ E y z) ∨ (E x z ∧ E y z) := by
  have back := reachReverse sym rx
  have xx := reachChain back rx
  have r := reachChain back ry
  have s := reachChain back rz
  by_cases h : E x y
  · by_cases k : E x z
    · exact .inl ⟨h,k⟩
    refine .inr (.inl ⟨h,Classical.byContradiction fun bad => ?_⟩)
    have := (componentGap one sym s xz k r s (Ne.symm yz)).mp bad
    grind
  right
  right
  constructor
  · apply Classical.byContradiction
    intro bad
    have := (componentGap one sym r xy h xx s (Ne.symm xz)).mp bad
    grind
  · apply Classical.byContradiction
    intro bad
    have := (componentGap one sym r xy h r s (Ne.symm yz)).mp bad
    grind

theorem gapIndependentTriple {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a d : T} (rd : Reach E a d)
    (ad : a ≠ d) (missing : ¬ E a d)
    (ys : List T) (clique : ys.Pairwise E) (within : ∀ y ∈ ys, Reach E a y)
    (full : ∀ y, Reach E a y → y ∉ ys → ¬ (y::ys).Pairwise E)
    (zs : List T) (other : zs.Pairwise E) (localZ : ∀ y ∈ zs, Reach E a y)
    (fullZ : ∀ y, Reach E a y → y ∉ zs → ¬ (y::zs).Pairwise E)
    (different : ¬ ∀ x, x ∈ ys ↔ x ∈ zs) :
    ∀ x y z, Reach E a x → Reach E a y → Reach E a z →
      x ≠ y → x ≠ z → y ≠ z → E x y ∨ E x z ∨ E y z := by
  intro x y z rx ry rz xy xz yz
  have cover := maximalGapOverlap one sym simple rd ad missing
    ys clique within full zs other localZ fullZ different
  have edge := gapAdjacency one sym simple rd ad missing
    ys clique within full zs other localZ fullZ different
  rw [edge x y rx ry xy,edge x z rx rz xz,edge y z ry rz yz]
  have hx := (cover x).2.mpr rx
  have hy := (cover y).2.mpr ry
  have hz := (cover z).2.mpr rz
  grind

/-- The complement within a component has matching number at most one. -/
theorem componentMissingPair {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a x y z w : T} (rx : Reach E a x) (ry : Reach E a y)
    (rz : Reach E a z) (rw : Reach E a w)
    (xy : x ≠ y) (zw : z ≠ w) (h : ¬ E x y) (k : ¬ E z w) :
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  have back := reachReverse sym rx
  exact (componentGap one sym (reachChain back ry) xy h
    (reachChain back rz) (reachChain back rw) (Ne.symm zw)).mp k

/-- Once a proper coloring repeats a color, all collisions have
the same endpoints, even if the component is infinite. -/
theorem componentColorCollision {T C : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a x y : T} (rx : Reach E a x) (ry : Reach E a y) (xy : x ≠ y)
    (color : T → C) (proper : ∀ z w, Reach E a z → Reach E a w → E z w → color z ≠ color w)
    (same : color x = color y) :
    ∀ z w, Reach E a z → Reach E a w → (color z = color w ↔
      z = w ∨ (z = x ∧ w = y) ∨ (z = y ∧ w = x)) := by
  intro z w rz rw
  constructor
  · intro equal
    by_cases h : z = w
    · exact .inl h
    exact .inr (componentMissingPair one sym rx ry rz rw xy h
      (fun e => proper x y rx ry e same) (fun e => proper z w rz rw e equal))
  · grind

/-- On a component with a known gap, proper colorings are exactly
the injective colorings and those identifying just the gap endpoints. -/
theorem componentColorDichotomy {T C : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (xy : x ≠ y) (gap : ¬ E x y) (c : T → C) :
    (∀ z w, Reach E a z → Reach E a w → E z w → c z ≠ c w) ↔
    (∀ z w, Reach E a z → Reach E a w → c z = c w → z = w) ∨
    (∀ z w, Reach E a z → Reach E a w → (c z = c w ↔
      z = w ∨ (z = x ∧ w = y) ∨ (z = y ∧ w = x))) := by
  constructor
  · intro proper
    by_cases eq : c x = c y
    · exact .inr (componentColorCollision one sym rx ry xy c proper eq)
    left
    intro z w rz rw same
    apply Classical.byContradiction
    intro ne
    have := componentMissingPair one sym rx ry rz rw xy ne gap
      (fun e => proper z w rz rw e same)
    grind
  · intro h z w rz rw edge same
    rcases h with inj | pair
    · exact simple w ((inj z w rz rw same) ▸ edge)
    rcases (pair z w rz rw).mp same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact simple _ edge
    · exact gap edge
    · exact gap (sym _ _ edge)

/-- A noninjective endomorphism of a component must collapse its
unique missing pair. Its image is a clique, so further iterations
cannot identify any more vertices. -/
theorem stableImage {T : Type} {E : T → T → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (simple : ∀ x, ¬ E x x) {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (xy : x ≠ y) (f : T → T) (hom : ∀ z w, E z w → E (f z) (f w))
    (same : f x = f y) :
    ∀ z w, Reach E a z → Reach E a w →
      (f z ≠ f w → E (f z) (f w)) ∧ (f (f z) = f (f w) ↔ f z = f w) := by
  intro z w rz rw
  have gap : ¬ E x y := fun e => simple (f y) (same ▸ hom x y e)
  have clique : f z ≠ f w → E (f z) (f w) := by
    intro ne
    apply hom
    apply Classical.byContradiction
    intro missing
    have zw : z ≠ w := fun eq => ne (congrArg f eq)
    have := componentMissingPair one sym rx ry rz rw xy zw gap missing
    grind
  refine ⟨clique,?_,fun eq => congrArg f eq⟩
  intro eq
  apply Classical.byContradiction
  intro ne
  have edge := hom _ _ (clique ne)
  rw [eq] at edge
  exact simple _ edge

/-- After a collision, every further graph homomorphism preserves
exactly the same equality classes on the original component. -/
theorem imageKernelBetween {T V U : Type} {E : T → T → Prop} {B : V → V → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (xy : x ≠ y) (f : T → V) (hom : ∀ z w, E z w → B (f z) (f w))
    (same : f x = f y) (g : V → U) (maps : ∀ z w, B z w → D (g z) (g w))
    (loopless : ∀ u, ¬ D u u) :
    ∀ z w, Reach E a z → Reach E a w →
      (g (f z) = g (f w) ↔ z = w ∨ (z = x ∧ w = y) ∨ (z = y ∧ w = x)) := by
  apply componentColorCollision one sym rx ry xy (fun t => g (f t)) _ (congrArg g same)
  intro z w _ _ edge eq
  have bad := maps _ _ (hom z w edge)
  change g (f z) = g (f w) at eq
  rw [eq] at bad
  exact loopless _ bad

theorem imageKernel {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (xy : x ≠ y) (f : T → T) (hom : ∀ z w, E z w → E (f z) (f w))
    (same : f x = f y) (g : T → U) (maps : ∀ z w, E z w → D (g z) (g w))
    (loopless : ∀ u, ¬ D u u) :
    ∀ z w, Reach E a z → Reach E a w →
      (g (f z) = g (f w) ↔ z = w ∨ (z = x ∧ w = y) ∨ (z = y ∧ w = x)) := by
  exact imageKernelBetween one sym rx ry xy f hom same g maps loopless

/-- A homomorphism into a loopless graph which identifies two
vertices of a component reflects adjacency throughout that component. -/
theorem collisionReflects {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (xy : x ≠ y) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (same : f x = f y) :
    ∀ z w, Reach E a z → Reach E a w → (D (f z) (f w) ↔ E z w) := by
  intro z w rz rw
  refine ⟨?_,hom z w⟩
  intro edge
  have gap : ¬ E x y := by
    intro h
    have bad := hom x y h
    rw [same] at bad
    exact loopless _ bad
  have ne : f z ≠ f w := by
    intro h
    rw [h] at edge
    exact loopless _ edge
  apply Classical.byContradiction
  intro missing
  have := componentMissingPair one sym rx ry rz rw xy
    (fun h => ne (congrArg f h)) gap missing
  grind

/-- If a homomorphism creates even one new adjacency, it is
injective on the component and its image is a clique. -/
theorem filledGapImage {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (gap : ¬ E x y) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (filled : D (f x) (f y)) :
    ∀ z w, Reach E a z → Reach E a w → z ≠ w → D (f z) (f w) ∧ f z ≠ f w := by
  intro z w rz rw zw
  have xy : x ≠ y := by
    rintro rfl
    exact loopless _ filled
  have edge : D (f z) (f w) := by
    by_cases h : E z w
    · exact hom z w h
    rcases componentMissingPair one sym rx ry rz rw xy zw gap h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact filled
    · exact rev _ _ filled
  refine ⟨edge,?_⟩
  intro same
  rw [same] at edge
  exact loopless _ edge

/-- On a component a homomorphism either reflects every edge
or embeds all vertices into a clique. -/
theorem componentMapDichotomy {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w)) :
    (∀ z w, Reach E a z → Reach E a w → (D (f z) (f w) ↔ E z w)) ∨
    (∀ z w, Reach E a z → Reach E a w → z ≠ w → D (f z) (f w) ∧ f z ≠ f w) := by
  by_cases extra : ∃ x y, Reach E a x ∧ Reach E a y ∧ ¬ E x y ∧ D (f x) (f y)
  · obtain ⟨x,y,rx,ry,gap,edge⟩ := extra
    exact .inr (filledGapImage one sym loopless rev rx ry gap f hom edge)
  left
  intro z w rz rw
  refine ⟨?_,hom z w⟩
  intro edge
  exact Classical.byContradiction fun gap => extra ⟨z,w,rz,rw,gap,edge⟩

/-- A pair of distinct nonadjacent images forces an induced
embedding on the entire source component. -/
theorem survivingGapEmbedding {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    {a x y : T} (rx : Reach E a x) (ry : Reach E a y)
    (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (distinct : f x ≠ f y) (missing : ¬ D (f x) (f y)) :
    ∀ z w, Reach E a z → Reach E a w →
      (D (f z) (f w) ↔ E z w) ∧ (f z = f w ↔ z = w) := by
  have xy : x ≠ y := fun h => distinct (congrArg f h)
  rcases componentMapDichotomy one sym loopless rev a f hom with reflect | clique
  · intro z w rz rw
    refine ⟨reflect z w rz rw,?_,congrArg f⟩
    intro eq
    apply Classical.byContradiction
    intro ne
    have gap : ¬ E z w := by
      intro e
      have edge := hom z w e
      rw [eq] at edge
      exact loopless _ edge
    have := componentMissingPair one sym rx ry rz rw xy ne (fun h => missing (hom x y h)) gap
    grind
  · exact False.elim (missing (clique x y rx ry xy).1)

/-- Any homomorphic image that is not a clique is an induced
copy of the component. The alternative allows collapsed vertices. -/
theorem componentImageClassification {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w)) :
    (∀ z w, Reach E a z → Reach E a w → f z ≠ f w → D (f z) (f w)) ∨
    (∀ z w, Reach E a z → Reach E a w →
      (D (f z) (f w) ↔ E z w) ∧ (f z = f w ↔ z = w)) := by
  by_cases gap : ∃ x y, Reach E a x ∧ Reach E a y ∧ f x ≠ f y ∧ ¬ D (f x) (f y)
  · obtain ⟨x,y,rx,ry,ne,missing⟩ := gap
    exact .inr (survivingGapEmbedding one sym loopless rev rx ry f hom ne missing)
  left
  intro z w rz rw ne
  exact Classical.byContradiction fun missing => gap ⟨z,w,rz,rw,ne,missing⟩

/-- Surjectivity onto a noncomplete target forces a unique lift
of every target vertex in the source component. -/
theorem uniqueComponentLift {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u)
    {u v : U} (ne : u ≠ v) (gap : ¬ D u v) :
    ∀ t, ∃ z, Reach E a z ∧ f z = t ∧ ∀ w, Reach E a w → f w = t → w = z := by
  obtain ⟨x,rx,hx⟩ := onto u
  obtain ⟨y,ry,hy⟩ := onto v
  have embed := survivingGapEmbedding one sym loopless rev rx ry f hom
    (by simpa [hx,hy] using ne) (by simpa [hx,hy] using gap)
  intro t
  obtain ⟨z,rz,hz⟩ := onto t
  exact ⟨z,rz,hz,fun w rw hw => (embed w z rw rz).2.mp (hw.trans hz.symm)⟩

theorem componentInverse {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u)
    {u v : U} (ne : u ≠ v) (gap : ¬ D u v) :
    ∃ g : U → T, (∀ t, Reach E a (g t) ∧ f (g t) = t) ∧
      (∀ z, Reach E a z → g (f z) = z) ∧
      (∀ b c, E (g b) (g c) ↔ D b c) := by
  have lifts := uniqueComponentLift one sym loopless rev a f hom onto ne gap
  let g := fun t => Classical.choose (lifts t)
  have spec : ∀ t, Reach E a (g t) ∧ f (g t) = t ∧
      ∀ w, Reach E a w → f w = t → w = g t :=
    fun t => Classical.choose_spec (lifts t)
  refine ⟨g,fun t => ⟨(spec t).1,(spec t).2.1⟩,
    fun z rz => ((spec (f z)).2.2 z rz rfl).symm,?_⟩
  have embed := survivingGapEmbedding one sym loopless rev (spec u).1 (spec v).1 f hom
    (by simpa only [(spec u).2.1,(spec v).2.1] using ne)
    (by simpa only [(spec u).2.1,(spec v).2.1] using gap)
  intro b c
  simpa only [(spec b).2.1,(spec c).2.1] using
    (embed _ _ (spec b).1 (spec c).1).1.symm

/-- The single-difference condition descends along a homomorphism
surjective on one component, including complete targets. -/
theorem imageSingleDifference {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) : singleDifference D := by
  intro b c d e bc db dc eb ec bd cd de
  obtain ⟨g,sectionG,_,edges⟩ := componentInverse one sym loopless rev a f hom onto dc.symm cd
  have inj : ∀ x y, g x = g y → x = y := by
    intro x y h
    exact (sectionG x).2.symm.trans ((congrArg f h).trans (sectionG y).2)
  rw [← edges b e,← edges c e]
  exact one _ _ _ _ ((edges b c).mpr bc)
    (fun h => db (inj _ _ h)) (fun h => dc (inj _ _ h))
    (fun h => eb (inj _ _ h)) (fun h => ec (inj _ _ h))
    ((edges b d).mpr bd) (fun h => cd ((edges c d).mp h)) (fun h => de (inj _ _ h))

theorem imageMissingPair {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c d e, b ≠ c → d ≠ e → ¬ D b c → ¬ D d e →
      (d = b ∧ e = c) ∨ (d = c ∧ e = b) := by
  intro b c d e bc de gap other
  obtain ⟨g,h,_,edges⟩ := componentInverse one sym loopless rev a f hom onto bc gap
  have inj : ∀ x y, g x = g y → x = y := by
    intro x y eq
    exact (h x).2.symm.trans ((congrArg f eq).trans (h y).2)
  have pair := componentMissingPair one sym (h b).1 (h c).1 (h d).1 (h e).1
    (fun eq => bc (inj _ _ eq)) (fun eq => de (inj _ _ eq))
    (fun edge => gap ((edges b c).mp edge)) (fun edge => other ((edges d e).mp edge))
  exact pair.imp (fun q => ⟨inj _ _ q.1,inj _ _ q.2⟩) (fun q => ⟨inj _ _ q.1,inj _ _ q.2⟩)

/-- Deleting either endpoint of a missing pair gives a clique
and an explicit retraction onto that clique. -/
theorem imageRetraction {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    [DecidableEq U] (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∃ g : U → U, (∀ x, g x ≠ b ∧ (x ≠ b → g x = x)) ∧
        ∀ x y, (D x y ↔ g x ≠ g y) := by
  intro b c bc gap
  let g := fun x => if x = b then c else x
  refine ⟨g,?_,?_⟩
  · intro x
    simp only [g]
    split <;> grind
  intro x y
  constructor
  · intro edge
    have xy : x ≠ y := by
      rintro rfl
      exact loopless _ edge
    have back : ¬ D c b := fun h => gap (rev _ _ h)
    simp only [g]
    split <;> split <;> grind
  · intro ne
    apply Classical.byContradiction
    intro missing
    have pair := imageMissingPair one sym loopless rev a f hom onto b c x y bc
      (fun eq => ne (congrArg g eq)) gap missing
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [g] at ne

/-- A palette colors this image exactly when it can label the
vertices remaining after one gap endpoint is removed injectively. -/
theorem imageColorCriterion {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    [DecidableEq U] (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ((∃ color : U → C, ∀ x y, D x y → color x ≠ color y) ↔
      ∃ label : {x : U // x ≠ b} → C, ∀ x y, label x = label y → x = y) := by
  intro b c bc gap
  obtain ⟨g,fix,edge⟩ := imageRetraction one sym loopless rev a f hom onto b c bc gap
  constructor
  · rintro ⟨color,proper⟩
    refine ⟨fun x => color x.val,?_⟩
    intro x y eq
    apply Subtype.ext
    apply Classical.byContradiction
    intro ne
    apply proper x.val y.val _ eq
    rw [edge,(fix _).2 x.property,(fix _).2 y.property]
    exact ne
  · rintro ⟨label,inj⟩
    refine ⟨fun x => label ⟨g x,(fix x).1⟩,?_⟩
    intro x y adj same
    exact (edge x y).mp adj (congrArg Subtype.val (inj _ _ same))

/-- A coloring on the clique extends precisely when the added
endpoint avoids the colors away from its unique nonneighbor. -/
theorem imagePrecolorExtension {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C, (∀ x y, x ≠ b → y ≠ b → D x y → color x ≠ color y) →
      ((∀ x y, D x y → color x ≠ color y) ↔
        ∀ x, x ≠ b → x ≠ c → color b ≠ color x) := by
  intro b c bc gap color partialColor
  constructor
  · intro proper x xb xc
    apply proper
    apply Classical.byContradiction
    intro missing
    have pair := imageMissingPair one sym loopless rev a f hom onto b c b x bc xb.symm gap missing
    grind
  · intro avoid x y edge
    by_cases hx : x = b
    · subst x
      exact avoid y (fun h => loopless b (h ▸ edge)) (fun h => gap (h ▸ edge))
    by_cases hy : y = b
    · subst y
      exact Ne.symm (avoid x hx (fun h => gap (rev _ _ (h ▸ edge))))
    exact partialColor x y hx hy edge

theorem imageSaturatedColor {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C, (∀ x y, x ≠ b → y ≠ b → D x y → color x ≠ color y) →
      (∀ t : C, ∃ x, x ≠ b ∧ color x = t) →
      ((∀ x y, D x y → color x ≠ color y) ↔ color b = color c) := by
  intro b c bc gap color partialColor full
  rw [imagePrecolorExtension one sym loopless rev a f hom onto b c bc gap color partialColor]
  constructor
  · intro avoid
    obtain ⟨x,xb,hx⟩ := full (color b)
    by_cases xc : x = c
    · exact hx.symm.trans (congrArg color xc)
    exact False.elim (avoid x xb xc hx.symm)
  · intro same x xb xc
    rw [same]
    apply partialColor c x bc.symm xb
    apply Classical.byContradiction
    intro missing
    have pair := imageMissingPair one sym loopless rev a f hom onto b c c x bc xc.symm gap missing
    grind

theorem imageColorFibers {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C,
      (∀ t : C, ∃ x, x ≠ b ∧ color x = t) →
      (∀ x y, D x y → color x ≠ color y) →
      ∀ x y, color x = color y ↔ x = y ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b) := by
  intro b c bc gap color full proper x y
  have same := (imageSaturatedColor one sym loopless rev a f hom onto b c bc gap
    color (fun x y _ _ => proper x y) full).mp proper
  constructor
  · intro eq
    by_cases xy : x = y
    · exact Or.inl xy
    have missing : ¬ D x y := fun h => proper x y h eq
    have pair := imageMissingPair one sym loopless rev a f hom onto b c x y bc xy gap missing
    grind
  · grind

theorem imageColorFactorization {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C,
      (∀ t : C, ∃ x, x ≠ b ∧ color x = t) →
      (∀ x y, D x y → color x ≠ color y) →
      ∀ (V : Type) (g : U → V), g b = g c ↔
        ∃ h : C → V, (∀ x, h (color x) = g x) ∧
          ∀ j : C → V, (∀ x, j (color x) = g x) → j = h := by
  intro b c bc gap color full proper V g
  have fibers := imageColorFibers one sym loopless rev a f hom onto b c bc gap color full proper
  constructor
  · intro same
    let rep := fun t => Classical.choose (full t)
    have eq : ∀ t, color (rep t) = t := fun t => (Classical.choose_spec (full t)).2
    refine ⟨fun t => g (rep t),?_,?_⟩
    · intro x
      have cases := (fibers (rep (color x)) x).mp (eq _)
      grind
    · intro j hj
      funext t
      exact (congrArg j (eq t)).symm.trans (hj (rep t))
  · rintro ⟨h,hg,_⟩
    rw [← hg b, ← hg c, (fibers b c).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))]

theorem imageColorRelabeling {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C,
      (∀ t : C, ∃ x, x ≠ b ∧ color x = t) →
      (∀ x y, D x y → color x ≠ color y) →
      ∀ (V : Type) (g : U → V), (∀ t, ∃ x, x ≠ b ∧ g x = t) →
        (∀ x y, D x y → g x ≠ g y) →
        ∃ h : C → V, (∀ x, h (color x) = g x) ∧
          (∀ x y, h x = h y → x = y) ∧ (∀ t, ∃ x, h x = t) := by
  intro b c bc gap color full proper V g allG good
  have left := imageColorFibers one sym loopless rev a f hom onto b c bc gap color full proper
  have right := imageColorFibers one sym loopless rev a f hom onto b c bc gap g allG good
  obtain ⟨h,eq,_⟩ := (imageColorFactorization one sym loopless rev a f hom onto b c bc gap
    color full proper V g).mp ((right b c).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  refine ⟨h,eq,?_,?_⟩
  · intro x y
    obtain ⟨u,_,rfl⟩ := full x
    obtain ⟨v,_,rfl⟩ := full y
    rw [eq,eq]
    exact fun e => (left u v).mpr ((right u v).mp e)
  · intro t
    obtain ⟨x,_,rfl⟩ := allG t
    exact ⟨color x,eq x⟩

theorem imageAdjacencyByColor {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C,
      (∀ t : C, ∃ x, x ≠ b ∧ color x = t) →
      (∀ x y, D x y → color x ≠ color y) →
      ∀ x y, D x y ↔ color x ≠ color y := by
  intro b c bc gap color full proper x y
  refine ⟨proper x y, ?_⟩
  intro distinct
  apply Classical.byContradiction
  intro missing
  have xy : x ≠ y := fun e => distinct (congrArg color e)
  have pair := imageMissingPair one sym loopless rev a f hom onto b c x y bc xy gap missing
  apply distinct
  apply (imageColorFibers one sym loopless rev a f hom onto b c bc gap color full proper x y).mpr
  grind

theorem imageCliqueRetraction {T U C : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ color : U → C,
      (∀ t : C, ∃ x, x ≠ b ∧ color x = t) →
      (∀ x y, D x y → color x ≠ color y) →
      ∃ r : U → U, (∀ x, r x ≠ b) ∧ (∀ x, x ≠ b → r x = x) ∧
        (∀ x y, D (r x) (r y) ↔ D x y) ∧ (∀ x, r (r x) = r x) := by
  intro b c bc gap color full proper
  let r := fun x => Classical.choose (full (color x))
  have avoid : ∀ x, r x ≠ b := fun x => (Classical.choose_spec (full (color x))).1
  have eq : ∀ x, color (r x) = color x := fun x => (Classical.choose_spec (full (color x))).2
  have fix : ∀ x, x ≠ b → r x = x := by
    intro x xb
    have rb := avoid x
    have cases := (imageColorFibers one sym loopless rev a f hom onto b c bc gap
      color full proper (r x) x).mp (eq x)
    grind
  refine ⟨r,avoid,fix,?_,fun x => fix _ (avoid x)⟩
  intro x y
  have adj := imageAdjacencyByColor one sym loopless rev a f hom onto b c bc gap color full proper
  rw [adj,adj,eq,eq]

theorem canonicalCliqueRetraction {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∃ r : U → U, r b = c ∧ (∀ x, x ≠ b → r x = x) ∧
        (∀ x y, D x y ↔ r x ≠ r y) ∧
        ∀ g : U → U, (∀ x, g x ≠ b) → (∀ x, x ≠ b → g x = x) →
          (∀ x y, D x y → D (g x) (g y)) → g = r := by
  classical
  intro b c bc gap
  let r := fun x => if x = b then c else x
  have rb : r b = c := by simp [r]
  have fix : ∀ x, x ≠ b → r x = x := fun x h => by simp [r,h]
  have adj : ∀ x y, D x y ↔ r x ≠ r y := by
    intro x y
    constructor
    · intro edge same
      have xy : x ≠ y := fun h => loopless y (h ▸ edge)
      have back := rev x y edge
      unfold r at same
      split at same <;> split at same <;> grind
    · intro ne
      apply Classical.byContradiction
      intro missing
      have xy : x ≠ y := fun h => ne (congrArg r h)
      have pair := imageMissingPair one sym loopless rev a f hom onto b c x y bc xy gap missing
      have rc := fix c bc.symm
      grind
  refine ⟨r,rb,fix,adj,?_⟩
  intro g avoid fixed preserve
  funext x
  by_cases h : x = b
  · subst x
    apply Classical.byContradiction
    intro ne
    have edge := (adj b (g b)).mpr (by rw [fix _ (avoid b)]; exact Ne.symm ne)
    have bad := preserve _ _ edge
    rw [fixed _ (avoid b)] at bad
    exact loopless _ bad
  · exact (fixed x h).trans (fix x h).symm

theorem classifyIdempotentImages {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ g : U → U, (∀ x y, D x y → D (g x) (g y)) → (∀ x, g (g x) = g x) →
        (∀ x, g x = x) ∨
        (g b = c ∧ ∀ x, x ≠ b → g x = x) ∨
        (g c = b ∧ ∀ x, x ≠ c → g x = x) := by
  intro b c bc gap g edge idem
  have moved : ∀ x, g x ≠ x → (x = b ∧ g x = c) ∨ (x = c ∧ g x = b) := by
    intro x h
    have miss : ¬ D x (g x) := by
      intro adj
      have bad := edge _ _ adj
      rw [idem] at bad
      exact loopless _ bad
    exact imageMissingPair one sym loopless rev a f hom onto b c x (g x) bc h.symm gap miss
  by_cases hb : g b = b
  · by_cases hc : g c = c
    · left
      intro x
      have := moved x
      grind
    · right
      right
      have := moved c hc
      grind
  · right
    left
    have := moved b hb
    have fixed := idem b
    grind

theorem endomorphismCollision {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ g : U → U, (∀ x y, D x y → D (g x) (g y)) →
        (∃ x y, x ≠ y ∧ g x = g y) →
        g b = g c ∧ (∀ x y, D x y ↔ g x ≠ g y) ∧
        (∀ x y, g x ≠ g y → D (g x) (g y)) := by
  intro b c bc gap g edge collision
  obtain ⟨x,y,xy,same⟩ := collision
  have miss : ¬ D x y := fun h => loopless (g y) (same ▸ edge x y h)
  have pair := imageMissingPair one sym loopless rev a f hom onto b c x y bc xy gap miss
  have eq : g b = g c := by grind
  have adj : ∀ u v, D u v ↔ g u ≠ g v := by
    intro u v
    constructor
    · intro h e
      exact loopless (g v) (e ▸ edge u v h)
    · intro ne
      apply Classical.byContradiction
      intro missing
      have uv : u ≠ v := fun e => ne (congrArg g e)
      have only := imageMissingPair one sym loopless rev a f hom onto b c u v bc uv gap missing
      grind
  exact ⟨eq,adj,fun u v h => edge u v ((adj u v).mpr h)⟩

theorem endpointCoverageRigidity {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ g : U → U, (∀ x y, D x y → D (g x) (g y)) →
        (∃ x, g x = b) → (∃ y, g y = c) →
        (∀ x y, g x = g y → x = y) ∧
        (∀ x y, D (g x) (g y) ↔ D x y) := by
  intro b c bc gap g edge first second
  obtain ⟨x,hx⟩ := first
  obtain ⟨y,hy⟩ := second
  have inj : ∀ u v, g u = g v → u = v := by
    intro u v same
    apply Classical.byContradiction
    intro ne
    have clique := (endomorphismCollision one sym loopless rev a f hom onto b c bc gap
      g edge ⟨u,v,ne,same⟩).2.2
    exact gap (by rw [← hx,← hy]; exact clique x y (by rw [hx,hy]; exact bc))
  have miss : ¬ D x y := fun h => gap (by rw [← hx,← hy]; exact edge x y h)
  have xy : x ≠ y := fun h => bc (hx.symm.trans ((congrArg g h).trans hy))
  have pair := imageMissingPair one sym loopless rev a f hom onto b c x y bc xy gap miss
  refine ⟨inj,?_⟩
  intro u v
  refine ⟨?_,edge u v⟩
  intro adj
  apply Classical.byContradiction
  intro missing
  have uv : u ≠ v := fun h => loopless (g v) (h ▸ adj)
  have other := imageMissingPair one sym loopless rev a f hom onto b c u v bc uv gap missing
  have back := rev _ _ adj
  grind

theorem surjectiveEndomorphismRigidity {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ g : U → U, (∀ x y, D x y → D (g x) (g y)) →
        (∀ u, ∃ x, g x = u) →
        (∀ x y, g x = g y → x = y) ∧
        (∀ x y, D (g x) (g y) ↔ D x y) := by
  intro b c bc gap g edge surj
  exact endpointCoverageRigidity one sym loopless rev a f hom onto b c bc gap g edge
    (surj b) (surj c)

theorem endomorphismImageDichotomy {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ g : U → U, (∀ x y, D x y → D (g x) (g y)) →
        ((g b = b ∧ g c = c) ∨ (g b = c ∧ g c = b)) ∨
        (∀ x y, g x ≠ g y → D (g x) (g y)) := by
  intro b c bc gap g edge
  by_cases covers : (∃ x, g x = b) ∧ (∃ y, g y = c)
  · left
    obtain ⟨inj,adj⟩ := endpointCoverageRigidity one sym loopless rev a f hom onto
      b c bc gap g edge covers.1 covers.2
    exact imageMissingPair one sym loopless rev a f hom onto b c (g b) (g c) bc
      (fun h => bc (inj b c h)) gap (fun h => gap ((adj b c).mp h))
  · right
    intro x y ne
    apply Classical.byContradiction
    intro missing
    have pair := imageMissingPair one sym loopless rev a f hom onto b c (g x) (g y)
      bc ne gap missing
    apply covers
    rcases pair with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨⟨x,h⟩,⟨y,k⟩⟩
    · exact ⟨⟨y,k⟩,⟨x,h⟩⟩

theorem compositionEndpointCriterion {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ g : U → U,
      ∀ h : U → U, (∀ x y, D x y → D (h x) (h y)) →
        let covers := fun k : U → U => (∃ x, k x = b) ∧ (∃ y, k y = c)
        covers (fun x => h (g x)) ↔ covers g ∧ covers h := by
  intro b c bc gap g h eh covers
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨?_,⟨⟨g x,hx⟩,⟨g y,hy⟩⟩⟩
    have ne : g x ≠ g y := fun e => bc (hx.symm.trans ((congrArg h e).trans hy))
    have miss : ¬ D (g x) (g y) := fun e => gap (by rw [← hx,← hy]; exact eh _ _ e)
    rcases imageMissingPair one sym loopless rev a f hom onto b c (g x) (g y)
      bc ne gap miss with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨⟨x,u⟩,⟨y,v⟩⟩
    · exact ⟨⟨y,v⟩,⟨x,u⟩⟩
  · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,first,second⟩
    obtain ⟨inj,adj⟩ := endpointCoverageRigidity one sym loopless rev a f hom onto
      b c bc gap h eh first second
    have pair := imageMissingPair one sym loopless rev a f hom onto b c (h b) (h c)
      bc (fun e => bc (inj _ _ e)) gap (fun e => gap ((adj _ _).mp e))
    rcases pair with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨⟨x,(congrArg h hx).trans u⟩,⟨y,(congrArg h hy).trans v⟩⟩
    · exact ⟨⟨y,(congrArg h hy).trans v⟩,⟨x,(congrArg h hx).trans u⟩⟩

theorem wordEndpointCriterion {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      let covers := fun k : U → U => (∃ x, k x = b) ∧ (∃ y, k y = c)
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        (covers (maps.foldr (fun h g x => h (g x)) (fun x => x)) ↔ ∀ h ∈ maps, covers h) := by
  intro b c bc gap covers maps
  induction maps with
  | nil =>
    intro _
    constructor
    · intro _ h hh
      cases hh
    · intro _
      exact ⟨⟨b,rfl⟩,⟨c,rfl⟩⟩
  | cons h maps ih =>
    intro edges
    have tail := ih (fun k hk => edges k (List.mem_cons_of_mem _ hk))
    have step := compositionEndpointCriterion one sym loopless rev a f hom onto b c bc gap
      (maps.foldr (fun h g x => h (g x)) (fun x => x)) h (edges h (by simp))
    rw [List.foldr_cons]
    refine Iff.trans step ?_
    constructor
    · rintro ⟨rest,head⟩ k hk
      rcases List.mem_cons.mp hk with rfl | member
      · exact head
      · exact tail.mp rest k member
    · intro all
      exact ⟨tail.mpr (fun k hk => all k (List.mem_cons_of_mem _ hk)),all h (by simp)⟩

theorem wordCliqueCriterion {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      let covers := fun k : U → U => (∃ x, k x = b) ∧ (∃ y, k y = c)
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        ((∀ x y, g x ≠ g y → D (g x) (g y)) ↔ ∃ h ∈ maps, ¬ covers h) := by
  intro b c bc gap covers maps edges g
  have criterion := wordEndpointCriterion one sym loopless rev a f hom onto b c bc gap maps edges
  constructor
  · intro clique
    apply Classical.byContradiction
    intro none
    have all : ∀ h ∈ maps, covers h := by
      intro h hh
      exact Classical.byContradiction fun bad => none ⟨h,hh,bad⟩
    have both : covers g := criterion.mpr all
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := both
    exact gap (by rw [← hx,← hy]; exact clique x y (by rw [hx,hy]; exact bc))
  · rintro ⟨h,hh,bad⟩ x y ne
    apply Classical.byContradiction
    intro missing
    apply bad
    apply (criterion.mp ?_) h hh
    change covers g
    rcases imageMissingPair one sym loopless rev a f hom onto b c (g x) (g y)
      bc ne gap missing with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨⟨x,u⟩,⟨y,v⟩⟩
    · exact ⟨⟨y,v⟩,⟨x,u⟩⟩

theorem wordReflectsAdjacency {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      let covers := fun k : U → U => (∃ x, k x = b) ∧ (∃ y, k y = c)
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (((∀ x y, g x = g y → x = y) ∧ (∀ x y, D (g x) (g y) ↔ D x y)) ↔
          ∀ h ∈ maps, covers h) := by
  intro b c bc gap covers maps edges g
  constructor
  · rintro ⟨inj,adj⟩ h hh
    apply Classical.byContradiction
    intro miss
    have clique := (wordCliqueCriterion one sym loopless rev a f hom onto b c bc gap
      maps edges).mpr ⟨h,hh,miss⟩
    exact gap ((adj b c).mp (clique b c (fun e => bc (inj b c e))))
  · intro all
    have both : covers g := (wordEndpointCriterion one sym loopless rev a f hom onto
      b c bc gap maps edges).mpr all
    have preserves : ∀ ms : List (U → U), (∀ h ∈ ms, ∀ x y, D x y → D (h x) (h y)) →
        ∀ x y, D x y →
          let k := ms.foldr (fun h k x => h (k x)) (fun x => x)
          D (k x) (k y) := by
      intro ms
      induction ms with
      | nil => exact fun _ _ _ e => e
      | cons h ms ih =>
        intro es x y e
        exact es h (by simp) _ _ (ih (fun k hk => es k (List.mem_cons_of_mem _ hk)) x y e)
    exact endpointCoverageRigidity one sym loopless rev a f hom onto b c bc gap g
      (preserves maps edges) both.1 both.2

theorem wordNonedgeTest {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      let covers := fun k : U → U => (∃ x, k x = b) ∧ (∃ y, k y = c)
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        ((∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) ↔ ∀ h ∈ maps, covers h) := by
  intro b c bc gap covers maps edges g
  constructor
  · rintro ⟨x,y,ne,missing⟩ h hh
    apply Classical.byContradiction
    intro miss
    have clique := (wordCliqueCriterion one sym loopless rev a f hom onto b c bc gap
      maps edges).mpr ⟨h,hh,miss⟩
    exact missing (clique x y ne)
  · intro all
    obtain ⟨inj,adj⟩ := (wordReflectsAdjacency one sym loopless rev a f hom onto
      b c bc gap maps edges).mpr all
    exact ⟨b,c,fun e => bc (inj b c e),fun e => gap ((adj b c).mp e)⟩

theorem idempotentWordDichotomy {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∀ x, g (g x) = g x) →
        (∀ x, g x = x) ∨ (∀ x y, g x ≠ g y → D (g x) (g y)) := by
  intro b c bc gap maps edges g idem
  let covers := fun k : U → U => (∃ x, k x = b) ∧ (∃ y, k y = c)
  by_cases h : ∀ h ∈ maps, covers h
  · have inj := ((wordReflectsAdjacency one sym loopless rev a f hom onto
      b c bc gap maps edges).mpr h).1
    exact Or.inl (fun x => inj (g x) x (idem x))
  · right
    intro x y ne
    apply Classical.byContradiction
    intro miss
    exact h ((wordNonedgeTest one sym loopless rev a f hom onto
      b c bc gap maps edges).mp ⟨x,y,ne,miss⟩)

theorem wordAbsorptionRigidity {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    ∀ b c, b ≠ c → ¬ D b c →
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        ∀ h : U → U, (∀ x y, D x y → D (h x) (h y)) →
          (∀ x, h (g x) = g x) → (∀ x, h (h x) = h x) → ∀ x, h x = x := by
  intro b c bc gap maps edges g witness h preserves fixes idem
  have cases := idempotentWordDichotomy one sym loopless rev a f hom onto b c bc gap
    [h] (by simp only [List.mem_singleton]; rintro k rfl; exact preserves) idem
  rcases cases with identity | clique
  · exact identity
  · obtain ⟨x,y,ne,miss⟩ := witness
    have adj : D (h (g x)) (h (g y)) :=
      clique (g x) (g y) (by change h (g x) ≠ h (g y); rwa [fixes, fixes])
    rw [fixes, fixes] at adj
    exact False.elim (miss adj)

theorem wordSurjectiveWithoutUniversalVertices {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) → ∀ u, ∃ x, g x = u := by
  intro maps edges g witness missing u
  obtain ⟨v,ne,nonedge⟩ := missing u
  have all := (wordNonedgeTest one sym loopless rev a f hom onto
    u v ne nonedge maps edges).mp witness
  exact ((wordEndpointCriterion one sym loopless rev a f hom onto
    u v ne nonedge maps edges).mpr all).1

theorem wordInverse {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∃ h : U → U, (∀ x, h (g x) = x) ∧ (∀ y, g (h y) = y) ∧
          (∀ x y, D (h x) (h y) ↔ D x y) := by
  intro maps edges g witness missing
  have ontoG : ∀ u, ∃ x, g x = u :=
    wordSurjectiveWithoutUniversalVertices one sym loopless rev a f hom onto
      maps edges witness missing
  let h := fun u => Classical.choose (ontoG u)
  have right : ∀ u, g (h u) = u := fun u => Classical.choose_spec (ontoG u)
  obtain ⟨v,ne,gap⟩ := missing (f a)
  have covers := (wordNonedgeTest one sym loopless rev a f hom onto
    (f a) v ne gap maps edges).mp witness
  obtain ⟨inj,adj⟩ := (wordReflectsAdjacency one sym loopless rev a f hom onto
    (f a) v ne gap maps edges).mpr covers
  refine ⟨h,fun x => inj _ _ (right (g x)),right,?_⟩
  intro x y
  have eq : D (g (h x)) (g (h y)) ↔ D (h x) (h y) := adj _ _
  rw [right, right] at eq
  exact eq.symm

theorem wordFactorInverse {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ h ∈ maps, ∃ k : U → U, (∀ x, k (h x) = x) ∧
          (∀ y, h (k y) = y) ∧ (∀ x y, D (k x) (k y) ↔ D x y) := by
  intro maps edges g witness missing h hh
  obtain ⟨v,ne,gap⟩ := missing (f a)
  have covers := (wordNonedgeTest one sym loopless rev a f hom onto
    (f a) v ne gap maps edges).mp witness
  have single : ∀ k ∈ [h], ∀ x y, D x y → D (k x) (k y) := by
    simp only [List.mem_singleton]
    rintro k rfl
    exact edges k hh
  have test := (wordNonedgeTest one sym loopless rev a f hom onto
    (f a) v ne gap [h] single).mpr (by
      intro k hk
      have eq : k = h := List.mem_singleton.mp hk
      exact eq.symm ▸ covers h hh)
  exact wordInverse one sym loopless rev a f hom onto [h] single test missing

theorem wordRearrangementInverse {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∃ k : U → U, (∀ x, k (r x) = x) ∧ (∀ y, r (k y) = y) ∧
            (∀ x y, D (k x) (k y) ↔ D x y) := by
  intro maps edges g witness missing ms sub
  have factors := wordFactorInverse one sym loopless rev a f hom onto maps edges witness missing
  induction ms with
  | nil => exact ⟨fun x => x,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
  | cons h ms ih =>
    obtain ⟨k,kl,kr,ka⟩ := factors h (sub h (by simp))
    obtain ⟨j,jl,jr,ja⟩ := ih (fun t ht => sub t (List.mem_cons_of_mem _ ht))
    let r := ms.foldr (fun t r x => t (r x)) (fun x => x)
    refine ⟨fun x => j (k x),?_,?_,fun x y => (ja _ _).trans (ka x y)⟩
    · intro x
      change j (k (h (r x))) = x
      rw [kl]
      exact jl x
    · intro y
      change h (r (j (k y))) = y
      exact (congrArg h (jr (k y))).trans (kr y)

theorem wordSimultaneousTransport {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ (I : Type) (x y : I → U), (∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ (∀ i, h (x i) = y i)) ↔
            ∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ (∀ i, h (r (x i)) = r (y i)) := by
  intro maps edges g witness missing ms sub r I x y
  obtain ⟨k,left,_,adj⟩ := wordRearrangementInverse one sym loopless rev a f hom onto
    maps edges witness missing ms sub
  have back : ∀ u, k (r u) = u := left
  have move : ∀ u v, D u v → D (r u) (r v) := by
    intro u v e
    apply (adj _ _).mp
    rwa [back,back]
  constructor
  · rintro ⟨h,homH,eq⟩
    exact ⟨fun z => r (h (k z)),fun u v e => move _ _ (homH _ _ ((adj u v).mpr e)),
      fun i => by simp only [back,eq]⟩
  · rintro ⟨h,homH,eq⟩
    exact ⟨fun z => k (h (r z)),fun u v e => (adj _ _).mpr (homH _ _ (move u v e)),
      fun i => by simp only [eq,back]⟩

theorem wordConjugationOrbit {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ x y, (∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ h x = y) ↔
            ∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ h (r x) = r y := by
  intro maps edges g witness missing ms sub r x y
  have transport := wordSimultaneousTransport one sym loopless rev a f hom onto
    maps edges witness missing ms sub Unit (fun _ => x) (fun _ => y)
  constructor
  · rintro ⟨h,homH,eq⟩
    obtain ⟨k,hk,e⟩ := transport.mp ⟨h,homH,fun _ => eq⟩
    exact ⟨k,hk,e ()⟩
  · rintro ⟨h,homH,eq⟩
    obtain ⟨k,hk,e⟩ := transport.mpr ⟨h,homH,fun _ => eq⟩
    exact ⟨k,hk,e ()⟩

theorem wordIndependentTransport {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ ns : List (U → U), (∀ h ∈ ns, h ∈ maps) →
          let t := ns.foldr (fun h t x => h (t x)) (fun x => x)
          ∀ (I : Type) (x y : I → U),
            (∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
            (∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (r (x i)) = t (y i)) := by
  intro maps edges g witness missing ms sub r ns sub' t I x y
  have inv := wordRearrangementInverse one sym loopless rev a f hom onto
    maps edges witness missing
  obtain ⟨k,left,_,adj⟩ := inv ms sub
  obtain ⟨j,other,_,rel⟩ := inv ns sub'
  have back : ∀ u, k (r u) = u := left
  have undo : ∀ u, j (t u) = u := other
  have move : ∀ u v, D u v → D (r u) (r v) := by
    intro u v e
    apply (adj _ _).mp
    rwa [back,back]
  have send : ∀ u v, D u v → D (t u) (t v) := by
    intro u v e
    apply (rel _ _).mp
    rwa [undo,undo]
  constructor
  · rintro ⟨h,homH,eq⟩
    exact ⟨fun z => t (h (k z)),fun u v e => send _ _ (homH _ _ ((adj u v).mpr e)),
      fun i => by simp only [back,eq]⟩
  · rintro ⟨h,homH,eq⟩
    exact ⟨fun z => j (h (r z)),fun u v e => (rel _ _).mpr (homH _ _ (move u v e)),
      fun i => by simp only [eq,undo]⟩

theorem wordTransportBijection {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ ns : List (U → U), (∀ h ∈ ns, h ∈ maps) →
          let t := ns.foldr (fun h t x => h (t x)) (fun x => x)
          ∃ F G : (U → U) → (U → U),
            (∀ h z, G (F h) z = h z) ∧ (∀ h z, F (G h) z = h z) ∧
            (∀ h x, F h (r x) = t (h x)) ∧
            (∀ h, (∀ u v, D u v → D (h u) (h v)) ↔
              (∀ u v, D u v → D (F h u) (F h v))) := by
  intro maps edges g witness missing ms sub r ns sub' t
  have inv := wordRearrangementInverse one sym loopless rev a f hom onto
    maps edges witness missing
  obtain ⟨k,left,right,adj⟩ := inv ms sub
  obtain ⟨j,other,forth,rel⟩ := inv ns sub'
  have back : ∀ u, k (r u) = u := left
  have undo : ∀ u, j (t u) = u := other
  have move : ∀ u v, D u v → D (r u) (r v) := by
    intro u v e
    apply (adj _ _).mp
    rwa [back,back]
  have send : ∀ u v, D u v → D (t u) (t v) := by
    intro u v e
    apply (rel _ _).mp
    rwa [undo,undo]
  have rk : ∀ u, r (k u) = u := right
  have tj : ∀ u, t (j u) = u := forth
  refine ⟨fun h z => t (h (k z)),fun h z => j (h (r z)),?_,?_,?_,?_⟩
  · intro h z
    change j (t (h (k (r z)))) = h z
    rw [undo,back]
  · intro h z
    change t (j (h (r (k z)))) = h z
    rw [tj,rk]
  · intro h x
    simp only [back]
  · intro h
    constructor
    · exact fun homH u v e => send _ _ (homH _ _ ((adj u v).mpr e))
    · intro homF u v e
      have a := (rel _ _).mpr (homF (r u) (r v) (move u v e))
      simpa only [back,undo] using a

theorem wordExtensionBijection {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ ns : List (U → U), (∀ h ∈ ns, h ∈ maps) →
          let t := ns.foldr (fun h t x => h (t x)) (fun x => x)
          ∀ (I : Type) (x y : I → U),
          let solves := fun (a b : I → U) (h : U → U) =>
            (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (a i) = b i
          ∃ F G : (U → U) → (U → U),
            (∀ h, G (F h) = h) ∧ (∀ h, F (G h) = h) ∧
            ∀ h, solves x y h ↔ solves (fun i => r (x i)) (fun i => t (y i)) (F h) := by
  intro maps edges g witness missing ms sub r ns sub' t I x y solves
  obtain ⟨F,G,back,forth,eval,adj⟩ := wordTransportBijection one sym loopless rev a f hom onto
    maps edges witness missing ms sub ns sub'
  obtain ⟨j,left,_,_⟩ := wordRearrangementInverse one sym loopless rev a f hom onto
    maps edges witness missing ns sub'
  let target := solves (fun i => r (x i)) (fun i => t (y i))
  have transport : ∀ h, solves x y h ↔ target (F h) := by
    intro h
    constructor
    · rintro ⟨homH,eq⟩
      exact ⟨(adj h).mp homH,fun i => (eval h (x i)).trans (congrArg t (eq i))⟩
    · rintro ⟨homH,eq⟩
      refine ⟨(adj h).mpr homH,?_⟩
      intro i
      have e : t (h (x i)) = t (y i) := (eval h (x i)).symm.trans (eq i)
      exact (left _).symm.trans ((congrArg j e).trans (left _))
  exact ⟨F,G,fun h => funext (back h),fun h => funext (forth h),transport⟩

theorem wordUniqueExtension {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ ns : List (U → U), (∀ h ∈ ns, h ∈ maps) →
          let t := ns.foldr (fun h t x => h (t x)) (fun x => x)
          ∀ (I : Type) (x y : I → U),
          let solves := fun (a b : I → U) (h : U → U) =>
            (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (a i) = b i
          let unique := fun a b => ∃ h, solves a b h ∧ ∀ k, solves a b k → k = h
          unique x y ↔ unique (fun i => r (x i)) (fun i => t (y i)) := by
  intro maps edges g witness missing ms sub r ns sub' t I x y solves unique
  obtain ⟨F,G,back,forth,transport⟩ := wordExtensionBijection one sym loopless rev a f hom onto
    maps edges witness missing ms sub ns sub' I x y
  let target := solves (fun i => r (x i)) (fun i => t (y i))
  have reverse : ∀ k, target k ↔ solves x y (G k) := by
    intro k
    have eq : solves x y (G k) ↔ target (F (G k)) := transport (G k)
    rw [forth] at eq
    exact eq.symm
  constructor
  · rintro ⟨h,ok,only⟩
    refine ⟨F h,(transport h).mp ok,?_⟩
    intro k hk
    exact (forth k).symm.trans (congrArg F (only _ ((reverse k).mp hk)))
  · rintro ⟨k,ok,only⟩
    refine ⟨G k,(reverse k).mp ok,?_⟩
    intro h hh
    exact (back h).symm.trans (congrArg G (only _ ((transport h).mp hh)))

theorem wordExtensionEquiv {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
      ∀ maps : List (U → U), (∀ h ∈ maps, ∀ x y, D x y → D (h x) (h y)) →
        let g := maps.foldr (fun h g x => h (g x)) (fun x => x)
        (∃ x y, g x ≠ g y ∧ ¬ D (g x) (g y)) →
        (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
        ∀ ms : List (U → U), (∀ h ∈ ms, h ∈ maps) →
          let r := ms.foldr (fun h r x => h (r x)) (fun x => x)
          ∀ ns : List (U → U), (∀ h ∈ ns, h ∈ maps) →
          let t := ns.foldr (fun h t x => h (t x)) (fun x => x)
          ∀ (I : Type) (x y : I → U),
          let solves := fun (a b : I → U) (h : U → U) =>
            (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (a i) = b i
          let S := {h // solves x y h}
          let Tgt := {h // solves (fun i => r (x i)) (fun i => t (y i)) h}
          ∃ f : S → Tgt, ∃ g : Tgt → S, (∀ h, g (f h) = h) ∧ (∀ h, f (g h) = h) := by
  intro maps edges g witness missing ms sub r ns sub' t I x y solves
  obtain ⟨F,G,back,forth,transport⟩ := wordExtensionBijection one sym loopless rev a f hom onto
    maps edges witness missing ms sub ns sub' I x y
  let target := solves (fun i => r (x i)) (fun i => t (y i))
  have reverse : ∀ k, target k → solves x y (G k) := by
    intro k hk
    apply (transport (G k)).mpr
    rw [forth]
    exact hk
  exact ⟨fun h => ⟨F h.val,(transport _).mp h.property⟩,
    fun h => ⟨G h.val,reverse _ h.property⟩,
    fun h => Subtype.ext (back h.val),fun h => Subtype.ext (forth h.val)⟩

theorem extensionInverseOfNonedge {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    ∀ h : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      ∃ k : U → U, (∀ i, k (y i) = x i) ∧ (∀ u, k (h u) = u) ∧
        (∀ u, h (k u) = u) ∧ (∀ u v, D (k u) (k v) ↔ D u v) := by
  rintro missing I x y ⟨i,j,ne,gap⟩ h edges fits
  have single : ∀ g ∈ [h], ∀ u v, D u v → D (g u) (g v) := by
    simp only [List.mem_singleton]
    rintro g rfl
    exact edges
  have witness : ∃ u v, h u ≠ h v ∧ ¬ D (h u) (h v) :=
    ⟨x i,x j,by rw [fits,fits]; exact ⟨ne,gap⟩⟩
  obtain ⟨k,left,right,adj⟩ := wordInverse one sym loopless rev a f hom onto
    [h] single witness missing
  refine ⟨k,?_,left,right,adj⟩
  intro l
  rw [← fits l]
  exact left (x l)

theorem extensionForcesInducedPattern {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    ∀ h : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      ∀ i j, (x i = x j ↔ y i = y j) ∧ (D (x i) (x j) ↔ D (y i) (y j)) := by
  intro missing I x y gap h edges fits i j
  obtain ⟨k,back,_,_,adj⟩ := extensionInverseOfNonedge one sym loopless rev a f hom onto
    missing I x y gap h edges fits
  constructor
  · constructor
    · intro eq
      exact (fits i).symm.trans ((congrArg h eq).trans (fits j))
    · intro eq
      exact (back i).symm.trans ((congrArg k eq).trans (back j))
  · have pair := adj (y i) (y j)
    rwa [back,back] at pair

theorem uniqueExtensionIffRigidSource {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    ∀ h : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      ((∀ g : U → U, (∀ u v, D u v → D (g u) (g v)) →
          (∀ i, g (x i) = y i) → g = h) ↔
       (∀ g : U → U, (∀ u v, D u v → D (g u) (g v)) →
          (∀ i, g (x i) = x i) → ∀ u, g u = u)) := by
  intro missing I x y gap h edges fits
  obtain ⟨k,back,left,right,adj⟩ := extensionInverseOfNonedge one sym loopless rev a f hom onto
    missing I x y gap h edges fits
  constructor
  · intro unique g ge fixed u
    have eq := unique (fun z => h (g z)) (fun a b e => edges _ _ (ge a b e))
      (fun i => (congrArg h (fixed i)).trans (fits i))
    have atU : h (g u) = h u := congrFun eq u
    exact (left _).symm.trans ((congrArg k atU).trans (left _))
  · intro rigid g ge matchY
    have eq := rigid (fun z => k (g z)) (fun a b e => (adj _ _).mpr (ge a b e))
      (fun i => (congrArg k (matchY i)).trans (back i))
    funext u
    exact (right (g u)).symm.trans (congrArg h (eq u))

theorem extensionStabilizerBijection {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    ∀ h : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      let S := {g : U → U // (∀ u v, D u v → D (g u) (g v)) ∧ ∀ i, g (x i) = x i}
      let Y := {g : U → U // (∀ u v, D u v → D (g u) (g v)) ∧ ∀ i, g (x i) = y i}
      ∃ F : S → Y, ∃ G : Y → S, (∀ g, G (F g) = g) ∧ (∀ g, F (G g) = g) := by
  intro missing I x y gap h edges fits S Y
  obtain ⟨k,back,left,right,adj⟩ := extensionInverseOfNonedge one sym loopless rev a f hom onto
    missing I x y gap h edges fits
  let F : S → Y := fun g => ⟨fun z => h (g.val z),
    fun u v e => edges _ _ (g.property.1 u v e),
    fun i => (congrArg h (g.property.2 i)).trans (fits i)⟩
  let G : Y → S := fun g => ⟨fun z => k (g.val z),
    fun u v e => (adj _ _).mpr (g.property.1 u v e),
    fun i => (congrArg k (g.property.2 i)).trans (back i)⟩
  exact ⟨F,G,fun g => Subtype.ext (funext (fun z => left (g.val z))),
    fun g => Subtype.ext (funext (fun z => right (g.val z)))⟩

theorem extensionDifference {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    ∀ h : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      ∀ g : U → U, (∀ u v, D u v → D (g u) (g v)) → (∀ i, g (x i) = y i) →
        ∃ p : U → U, (∀ i, p (x i) = x i) ∧ (∀ u v, D (p u) (p v) ↔ D u v) ∧
          (∀ u, h (p u) = g u) ∧ (∀ q : U → U, (∀ u, h (q u) = g u) → q = p) := by
  intro missing I x y gap h edges fits g ge gf
  have inv := extensionInverseOfNonedge one sym loopless rev a f hom onto missing I x y gap
  obtain ⟨k,back,left,right,adj⟩ := inv h edges fits
  obtain ⟨l,_,gl,_,ga⟩ := inv g ge gf
  refine ⟨fun u => k (g u),fun i => (congrArg k (gf i)).trans (back i),?_,
    fun u => right (g u),?_⟩
  · intro u v
    have pair := ga (g u) (g v)
    rw [gl,gl] at pair
    exact (adj _ _).trans pair.symm
  · intro q eq
    funext u
    exact (left (q u)).symm.trans (congrArg k (eq u))

theorem extensionReversible {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∃ i j, x i ≠ x j ∧ ¬ D (x i) (x j)) →
    ((∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
     (∃ k : U → U, (∀ u v, D u v → D (k u) (k v)) ∧ ∀ i, k (y i) = x i)) := by
  intro missing I x y yg xg
  have inv := extensionInverseOfNonedge one sym loopless rev a f hom onto missing I
  constructor
  · rintro ⟨h,edges,fits⟩
    obtain ⟨k,back,_,_,adj⟩ := inv x y yg h edges fits
    exact ⟨k,fun u v => (adj u v).mpr,back⟩
  · rintro ⟨k,edges,fits⟩
    obtain ⟨h,back,_,_,adj⟩ := inv y x xg k edges fits
    exact ⟨h,fun u v => (adj u v).mpr,back⟩

theorem extensionRigidOnSeparatingSample {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, (∀ i, D u (x i) ↔ D v (x i)) → u = v) →
    ∀ h g : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      (∀ u v, D u v → D (g u) (g v)) → (∀ i, g (x i) = y i) → h = g := by
  intro missing I x y gap separates h g he hf ge gf
  obtain ⟨p,fix,adj,eq,_⟩ :=
    extensionDifference one sym loopless rev a f hom onto missing I x y gap h he hf g ge gf
  funext u
  have fixed : p u = u := by
    apply separates
    intro i
    have pair := adj u (x i)
    rw [fix i] at pair
    exact pair
  simpa only [fixed] using eq u

theorem extensionRigidOnTarget {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, (∀ i, D u (y i) ↔ D v (y i)) → u = v) →
    ∀ h g : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      (∀ u v, D u v → D (g u) (g v)) → (∀ i, g (x i) = y i) → h = g := by
  intro missing I x y gap separates h g he hf ge gf
  have inv := extensionInverseOfNonedge one sym loopless rev a f hom onto missing I x y gap
  obtain ⟨k,ky,kh,_,ka⟩ := inv h he hf
  obtain ⟨l,ly,lg,_,la⟩ := inv g ge gf
  funext u
  apply separates
  intro i
  have p := ka (h u) (y i)
  have q := la (g u) (y i)
  rw [kh,ky] at p
  rw [lg,ly] at q
  exact p.symm.trans q

theorem extensionSignatureCriterion {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, (∀ i, D u (y i) ↔ D v (y i)) → u = v) →
    ((∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
      (∀ i j, D (x i) (x j) ↔ D (y i) (y j)) ∧
      (∀ u, ∃ v, ∀ i, D u (x i) ↔ D v (y i)) ∧
      (∀ u v r s, (∀ i, D u (x i) ↔ D r (y i)) →
        (∀ i, D v (x i) ↔ D s (y i)) → D u v → D r s)) := by
  intro missing I x y gap sep
  constructor
  · rintro ⟨h,he,hf⟩
    obtain ⟨k,ky,kh,_,ka⟩ :=
      extensionInverseOfNonedge one sym loopless rev a f hom onto missing I x y gap h he hf
    have sig (u : U) (i : I) : D u (x i) ↔ D (h u) (y i) := by
      have p := ka (h u) (y i)
      rw [kh,ky] at p
      exact p
    refine ⟨fun i j => ?_,fun u => ⟨h u,sig u⟩,?_⟩
    · simpa only [hf] using sig (x i) j
    · intro u v r s hr hs edge
      rw [sep r (h u) (fun i => (hr i).symm.trans (sig u i)),
          sep s (h v) (fun i => (hs i).symm.trans (sig v i))]
      exact he u v edge
  · rintro ⟨pairs,existsSig,compatible⟩
    let h := fun u => Classical.choose (existsSig u)
    have sig (u : U) : ∀ i, D u (x i) ↔ D (h u) (y i) :=
      Classical.choose_spec (existsSig u)
    exact ⟨h,fun u v => compatible u v _ _ (sig u) (sig v),
      fun i => sep _ _ (fun j => (sig (x i) j).symm.trans (pairs i j))⟩

theorem extensionEdgeWitnessCriterion {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, (∀ i, D u (y i) ↔ D v (y i)) → u = v) →
    ((∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
      (∀ i j, D (x i) (x j) ↔ D (y i) (y j)) ∧
      (∀ u, ∃ v, ∀ i, D u (x i) ↔ D v (y i)) ∧
      (∀ u v, D u v → ∃ r s, D r s ∧
        (∀ i, D u (x i) ↔ D r (y i)) ∧ (∀ i, D v (x i) ↔ D s (y i)))) := by
  intro missing I x y gap sep
  rw [extensionSignatureCriterion one sym loopless rev a f hom onto missing I x y gap sep]
  constructor
  · rintro ⟨pairs,vertices,edges⟩
    refine ⟨pairs,vertices,?_⟩
    intro u v edge
    obtain ⟨r,hr⟩ := vertices u
    obtain ⟨s,hs⟩ := vertices v
    exact ⟨r,s,edges u v r s hr hs edge,hr,hs⟩
  · rintro ⟨pairs,vertices,edges⟩
    refine ⟨pairs,vertices,?_⟩
    intro u v r s hr hs edge
    obtain ⟨p,q,hpq,hp,hq⟩ := edges u v edge
    rw [sep r p (fun i => (hr i).symm.trans (hp i)),
        sep s q (fun i => (hs i).symm.trans (hq i))]
    exact hpq

theorem extensionUnsampledEdges {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, (∀ i, D u (y i) ↔ D v (y i)) → u = v) →
    ((∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
      (∀ i j, D (x i) (x j) ↔ D (y i) (y j)) ∧
      (∀ u, ∃ v, ∀ i, D u (x i) ↔ D v (y i)) ∧
      (∀ u v, (∀ i, u ≠ x i) → (∀ i, v ≠ x i) → D u v → ∃ r s, D r s ∧
        (∀ i, D u (x i) ↔ D r (y i)) ∧ (∀ i, D v (x i) ↔ D s (y i)))) := by
  intro missing I x y gap sep
  rw [extensionEdgeWitnessCriterion one sym loopless rev a f hom onto missing I x y gap sep]
  constructor
  · rintro ⟨pairs,vertices,edges⟩
    exact ⟨pairs,vertices,fun u v _ _ => edges u v⟩
  · rintro ⟨pairs,vertices,edges⟩
    refine ⟨pairs,vertices,?_⟩
    intro u v edge
    by_cases left : ∃ i, u = x i
    · obtain ⟨i,rfl⟩ := left
      obtain ⟨s,hs⟩ := vertices v
      exact ⟨y i,s,rev _ _ ((hs i).mp (rev _ _ edge)),pairs i,hs⟩
    by_cases right : ∃ i, v = x i
    · obtain ⟨i,rfl⟩ := right
      obtain ⟨r,hr⟩ := vertices u
      exact ⟨r,y i,(hr i).mp edge,hr,pairs i⟩
    exact edges u v (fun i e => left ⟨i,e⟩) (fun i e => right ⟨i,e⟩) edge

theorem extensionVertexCover {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, (∀ i, D u (y i) ↔ D v (y i)) → u = v) →
    (∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i)) →
    ((∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
      (∀ i j, D (x i) (x j) ↔ D (y i) (y j)) ∧
      (∀ u, (∀ i, u ≠ x i) → ∃ v, ∀ i, D u (x i) ↔ D v (y i))) := by
  intro missing I x y gap sep cover
  rw [extensionUnsampledEdges one sym loopless rev a f hom onto missing I x y gap sep]
  constructor
  · rintro ⟨pairs,vertices,_⟩
    exact ⟨pairs,fun u _ => vertices u⟩
  · rintro ⟨pairs,vertices⟩
    refine ⟨pairs,?_,?_⟩
    · intro u
      by_cases hit : ∃ i, u = x i
      · obtain ⟨i,rfl⟩ := hit
        exact ⟨y i,pairs i⟩
      exact vertices u (fun i h => hit ⟨i,h⟩)
    · intro u v hu hv edge
      rcases cover u v edge with ⟨i,h⟩ | ⟨i,h⟩
      · exact False.elim (hu i h)
      · exact False.elim (hv i h)

theorem extensionCoverInclusion {U : Type} {D : U → U → Prop}
    (rev : ∀ u v, D u v → D v u) (I : Type) (x y : I → U) :
    (∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i)) →
    ((∃ h : U → U, (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i) ↔
      (∀ i j, x i = x j → y i = y j) ∧
      (∀ i j, D (x i) (x j) → D (y i) (y j)) ∧
      (∀ u, (∀ i, u ≠ x i) → ∃ v, ∀ i, D u (x i) → D v (y i))) := by
  intro cover
  constructor
  · rintro ⟨h,edges,fits⟩
    refine ⟨fun i j eq => ?_,fun i j e => ?_,fun u _ => ⟨h u,fun i e => ?_⟩⟩
    · rw [← fits,← fits,eq]
    · simpa only [fits] using edges _ _ e
    · simpa only [fits] using edges _ _ e
  · rintro ⟨consistent,pairs,outside⟩
    have choices (u : U) : ∃ v, (∀ i, u = x i → v = y i) ∧
        (∀ i, D u (x i) → D v (y i)) := by
      by_cases hit : ∃ i, u = x i
      · obtain ⟨i,rfl⟩ := hit
        exact ⟨y i,consistent i,pairs i⟩
      have miss : ∀ i, u ≠ x i := fun i e => hit ⟨i,e⟩
      obtain ⟨v,hv⟩ := outside u miss
      exact ⟨v,fun i e => False.elim (miss i e),hv⟩
    let h := fun u => Classical.choose (choices u)
    have fits (i : I) : h (x i) = y i := (Classical.choose_spec (choices (x i))).1 i rfl
    refine ⟨h,?_,fits⟩
    intro u v e
    rcases cover u v e with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [fits]
      exact rev _ _ ((Classical.choose_spec (choices v)).2 i (rev _ _ e))
    · rw [fits]
      exact (Classical.choose_spec (choices u)).2 i e

theorem extensionCoverForced {U : Type} {D : U → U → Prop}
    (rev : ∀ u v, D u v → D v u) (I : Type) (x y : I → U)
    (cover : ∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i))
    (h : U → U) (edges : ∀ u v, D u v → D (h u) (h v))
    (fits : ∀ i, h (x i) = y i) :
    (∀ g : U → U, (∀ u v, D u v → D (g u) (g v)) → (∀ i, g (x i) = y i) → g = h) ↔
    (∀ u, (∀ i, u ≠ x i) → ∀ r, (∀ i, D u (x i) → D r (y i)) → r = h u) := by
  constructor
  · intro unique u miss r ok
    classical
    let g := fun v => if v = u then r else h v
    have fixed (i : I) : g (x i) = y i := by simp [g,Ne.symm (miss i),fits]
    have incident (v : U) (i : I) (e : D v (x i)) : D (g v) (g (x i)) := by
      rw [fixed]
      by_cases eq : v = u
      · subst v
        simpa [g] using ok i e
      · simpa [g,eq,fits] using edges v (x i) e
    have hom (v w : U) (e : D v w) : D (g v) (g w) := by
      rcases cover v w e with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact rev _ _ (incident w i (rev _ _ e))
      · exact incident v i e
    simpa [g] using congrFun (unique g hom fixed) u
  · intro forced g hom fixed
    funext u
    by_cases hit : ∃ i, u = x i
    · obtain ⟨i,rfl⟩ := hit
      rw [fixed,fits]
    apply forced u (fun i e => hit ⟨i,e⟩)
    intro i e
    simpa only [fixed] using hom u (x i) e

/-- Independent choices off the cover give all extensions, without repetitions. -/
theorem extensionCoverProduct {U I : Type} {D : U → U → Prop}
    (rev : ∀ u v, D u v → D v u) (x y : I → U)
    (cover : ∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i))
    (consistent : ∀ i j, x i = x j → y i = y j)
    (pairs : ∀ i j, D (x i) (x j) → D (y i) (y j)) :
    let A := {h : U → U // (∀ u v, D u v → D (h u) (h v)) ∧ ∀ i, h (x i) = y i}
    let B := (u : {u : U // ∀ i, u ≠ x i}) → {r : U // ∀ i, D u.val (x i) → D r (y i)}
    ∃ (F : A → B) (G : B → A), (∀ h, G (F h) = h) ∧ (∀ g, F (G g) = g) := by
  classical
  intro A B
  let F : A → B := fun h u => ⟨h.val u.val,fun i e => by
    rw [← h.property.2 i]
    exact h.property.1 _ _ e⟩
  let lift (g : B) (u : U) :=
    if hit : ∃ i, u = x i then y (Classical.choose hit)
    else (g ⟨u,fun i e => hit ⟨i,e⟩⟩).val
  have fits (g : B) (i : I) : lift g (x i) = y i := by
    have hit : ∃ j, x i = x j := ⟨i,rfl⟩
    unfold lift
    rw [dite_eq_left hit]
    exact consistent _ _ (Classical.choose_spec hit).symm
  have inc (g : B) (u : U) (i : I) (e : D u (x i)) : D (lift g u) (lift g (x i)) := by
    rw [fits]
    by_cases h : ∃ j, u = x j
    · obtain ⟨j,rfl⟩ := h
      rw [fits]
      exact pairs j i e
    unfold lift
    rw [dite_eq_right h]
    exact (g ⟨u,fun j eq => h ⟨j,eq⟩⟩).property i e
  let G : B → A := fun g => ⟨lift g,by
    constructor
    · intro u v e
      rcases cover u v e with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact rev _ _ (inc g v i (rev _ _ e))
      · exact inc g u i e
    · exact fits g⟩
  refine ⟨F,G,?_,?_⟩
  · intro h
    apply Subtype.ext
    funext u
    change lift (F h) u = h.val u
    by_cases hit : ∃ i, u = x i
    · obtain ⟨i,rfl⟩ := hit
      rw [fits,h.property.2]
    unfold lift
    simp only [dite_eq_right hit]
    try rfl
  · intro g
    funext u
    apply Subtype.ext
    change lift g u.val = (g u).val
    have miss : ¬ ∃ i, u.val = x i := fun ⟨i,e⟩ => u.property i e
    unfold lift
    rw [dite_eq_right miss] <;> rfl

/-- Any Boolean selection between two extensions is again an extension.
    Distinct selections are detectable wherever the maps disagree. -/
theorem coverExtensionCube {U I : Type} {D : U → U → Prop}
    (x y : I → U)
    (cover : ∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i))
    (h g : U → U)
    (he : ∀ u v, D u v → D (h u) (h v)) (hf : ∀ i, h (x i) = y i)
    (ge : ∀ u v, D u v → D (g u) (g v)) (gf : ∀ i, g (x i) = y i) :
    let pick := fun (b : U → Bool) u => if b u then h u else g u
    (∀ b, (∀ u v, D u v → D (pick b u) (pick b v)) ∧ ∀ i, pick b (x i) = y i) ∧
    (∀ b c, pick b = pick c ↔ ∀ u, h u ≠ g u → b u = c u) := by
  intro pick
  have fit (b : U → Bool) (i : I) : pick b (x i) = y i := by simp [pick,hf,gf]
  constructor
  · intro b
    refine ⟨?_,fit b⟩
    intro u v edge
    have p := he _ _ edge
    have q := ge _ _ edge
    rcases cover u v edge with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [fit]
      rw [hf] at p
      rw [gf] at q
      unfold pick
      split <;> assumption
    · rw [fit]
      rw [hf] at p
      rw [gf] at q
      unfold pick
      split <;> assumption
  · intro b c
    constructor
    · intro eq u ne
      have e := congrFun eq u
      cases hb : b u <;> cases hc : c u <;> simp [pick,hb,hc] at e ⊢
      · exact ne e.symm
      · exact ne e
    · intro same
      funext u
      by_cases eq : h u = g u
      · simp [pick,eq]
      · simp [pick,same u eq]

theorem extensionMixingCriterion {U I : Type} {D : U → U → Prop}
    (x y : I → U)
    (h g : U → U)
    (he : ∀ u v, D u v → D (h u) (h v)) (hf : ∀ i, h (x i) = y i)
    (ge : ∀ u v, D u v → D (g u) (g v)) (gf : ∀ i, g (x i) = y i) :
    let pick := fun (b : U → Bool) u => if b u then h u else g u
    (∀ b, (∀ u v, D u v → D (pick b u) (pick b v)) ∧ ∀ i, pick b (x i) = y i) ↔
      ∀ u v, u ≠ v → D u v → D (h u) (g v) ∧ D (g u) (h v) := by
  intro pick
  constructor
  · classical
    intro all u v ne edge
    have p := (all (fun w => decide (w = u))).1 u v edge
    have q := (all (fun w => decide (w = v))).1 u v edge
    exact ⟨by simpa [pick,Ne.symm ne] using p,by simpa [pick,ne] using q⟩
  · intro cross b
    refine ⟨?_,fun i => by simp [pick,hf,gf]⟩
    intro u v edge
    by_cases eq : u = v
    · subst v
      unfold pick
      split
      · exact he _ _ edge
      · exact ge _ _ edge
    obtain ⟨p,q⟩ := cross u v eq edge
    have a := he _ _ edge
    have c := ge _ _ edge
    unfold pick
    split <;> split <;> assumption

/-- Pairwise compatibility suffices for arbitrary indexed choices,
    including directed relations with loops. -/
theorem familyMixingCriterion {U I J : Type} {D : U → U → Prop}
    (x y : I → U) (h : J → U → U)
    (edges : ∀ j u v, D u v → D (h j u) (h j v))
    (fits : ∀ j i, h j (x i) = y i) :
    (∀ choice : U → J, (∀ u v, D u v → D (h (choice u) u) (h (choice v) v)) ∧
      ∀ i, h (choice (x i)) (x i) = y i) ↔
    ∀ j k u v, u ≠ v → D u v → D (h j u) (h k v) := by
  constructor
  · classical
    intro all j k u v ne edge
    have p := (all (fun w => if w = u then j else k)).1 u v edge
    simpa [Ne.symm ne] using p
  · intro cross choice
    refine ⟨?_,fun i => fits _ i⟩
    intro u v edge
    by_cases eq : u = v
    · subst v
      exact edges _ _ _ edge
    exact cross _ _ _ _ eq edge

theorem distinctExtensionsConflict {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    ∀ h g : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      (∀ u v, D u v → D (g u) (g v)) → (∀ i, g (x i) = y i) →
      ∀ u, h u ≠ g u → ∃ v, D u v ∧ ¬ D (g u) (h v) ∧ h v ≠ g v := by
  classical
  intro missing I x y gap h g he hf ge gf u ne
  have inv := extensionInverseOfNonedge one sym loopless rev a f hom onto missing I x y gap
  obtain ⟨k,_,_,right,_⟩ := inv h he hf
  apply Classical.byContradiction
  intro no
  have mixed (v : U) (e : D u v) : D (g u) (h v) := by
    apply Classical.byContradiction
    intro fail
    exact no ⟨v,e,fail,fun eq => fail (eq.symm ▸ ge u v e)⟩
  let p := fun v => if v = u then g u else h v
  have fits (i : I) : p (x i) = y i := by
    have miss : x i ≠ u := fun eq => ne (eq ▸ (hf i).trans (gf i).symm)
    simp [p,miss,hf]
  have hom (v w : U) (e : D v w) : D (p v) (p w) := by
    unfold p
    split <;> split
    · subst v; subst w; exact ge _ _ e
    · subst v; exact mixed w e
    · subst w; exact rev _ _ (mixed v (rev _ _ e))
    · exact he _ _ e
  obtain ⟨l,_,left,_,_⟩ := inv p hom fits
  have diff : k (g u) ≠ u := fun eq => ne ((congrArg h eq).symm.trans (right _))
  have clash : p (k (g u)) = p u := by simp [p,diff,right]
  exact diff ((left _).symm.trans ((congrArg l clash).trans (left _)))

theorem extensionUniqueOnCover {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i)) →
    ∀ h g : U → U, (∀ u v, D u v → D (h u) (h v)) → (∀ i, h (x i) = y i) →
      (∀ u v, D u v → D (g u) (g v)) → (∀ i, g (x i) = y i) → h = g := by
  intro missing I x y gap cover h g he hf ge gf
  funext u
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,edge,_,diff⟩ :=
    distinctExtensionsConflict one sym loopless rev a f hom onto missing I x y gap
      h g he hf ge gf u ne
  rcases cover u v edge with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ne ((hf i).trans (gf i).symm)
  · exact diff ((hf i).trans (gf i).symm)

theorem coverLocalObstruction {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x y : I → U), (∃ i j, y i ≠ y j ∧ ¬ D (y i) (y j)) →
    (∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i)) →
    (∀ i j, x i = x j → y i = y j) →
    (∀ i j, D (x i) (x j) → D (y i) (y j)) →
    ∀ u, (∀ i, u ≠ x i) → ∀ r s, r ≠ s →
      (∀ i, D u (x i) → D r (y i)) → (∀ i, D u (x i) → D s (y i)) →
      ∃ v, (∀ i, v ≠ x i) ∧ ∀ t, ∃ i, D v (x i) ∧ ¬ D t (y i) := by
  classical
  intro missing I x y gap cover consistent pairs u miss r s ne hr hs
  apply Classical.byContradiction
  intro no
  have outside (v : U) (hv : ∀ i, v ≠ x i) : ∃ t, ∀ i, D v (x i) → D t (y i) := by
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨v,hv,fun t => ?_⟩
    apply Classical.byContradiction
    intro none
    exact bad ⟨t,fun i e => Classical.byContradiction (fun fail => none ⟨i,e,fail⟩)⟩
  obtain ⟨h,he,hf⟩ := (extensionCoverInclusion rev I x y cover).mpr ⟨consistent,pairs,outside⟩
  have forced := (extensionCoverForced rev I x y cover h he hf).mp
    (fun g ge gf => extensionUniqueOnCover one sym loopless rev a f hom onto missing I x y
      gap cover g h ge gf he hf)
  exact ne ((forced u miss r hr).trans (forced u miss s hs).symm)

theorem coverSeparatesOutside {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ (I : Type) (x : I → U), (∃ i j, x i ≠ x j ∧ ¬ D (x i) (x j)) →
    (∀ u v, D u v → (∃ i, u = x i) ∨ (∃ i, v = x i)) →
    ∀ u, (∀ i, u ≠ x i) → ∀ v, u ≠ v →
      ∃ i, D u (x i) ∧ ¬ D v (x i) := by
  classical
  intro missing I x gap cover u outside v ne
  apply Classical.byContradiction
  intro none
  have incl (i : I) (edge : D u (x i)) : D v (x i) :=
    Classical.byContradiction (fun bad => none ⟨i,edge,bad⟩)
  obtain ⟨w,_,blocked⟩ := coverLocalObstruction one sym loopless rev a f hom onto
    missing I x x gap cover (fun _ _ h => h) (fun _ _ h => h)
    u outside u v ne (fun _ e => e) incl
  obtain ⟨_,edge,absent⟩ := blocked w
  exact absent edge

theorem imageNeighborhoodAntichain {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ u v, u ≠ v → ∃ w, D u w ∧ ¬ D v w := by
  classical
  intro missing u v ne
  have neighbor : ∃ w, D u w := by
    apply Classical.byContradiction
    intro isolated
    have same (z : T) (hz : Reach E a z) : f z = u ↔ f a = u := by
      induction hz with
      | start => exact Iff.rfl
      | step prev e ih =>
        have d := hom _ _ e
        constructor
        · intro eq
          rw [eq] at d
          exact False.elim (isolated ⟨_,rev _ _ d⟩)
        · intro eq
          rw [ih.mpr eq] at d
          exact False.elim (isolated ⟨_,d⟩)
    obtain ⟨b,hb,eb⟩ := onto u
    obtain ⟨c,hc,ec⟩ := onto v
    exact ne (((same c hc).mpr ((same b hb).mp eb)).symm.trans ec)
  obtain ⟨w,edge⟩ := neighbor
  obtain ⟨z,diff,gap⟩ := missing w
  let I := {i : U // i ≠ u}
  let x : I → U := fun i => i.val
  have cover (i j : U) (e : D i j) : (∃ k, i = x k) ∨ (∃ k, j = x k) := by
    by_cases h : i = u
    · subst i
      exact Or.inr ⟨⟨j,fun eq => loopless u (eq ▸ e)⟩,rfl⟩
    exact Or.inl ⟨⟨i,h⟩,rfl⟩
  have hw : w ≠ u := by intro h; subst w; exact loopless u edge
  have hz : z ≠ u := by intro h; subst z; exact gap (rev _ _ edge)
  obtain ⟨i,h,k⟩ := coverSeparatesOutside one sym loopless rev a f hom onto missing I x
    ⟨⟨w,hw⟩,⟨z,hz⟩,diff,gap⟩ cover u (fun i => Ne.symm i.property) v ne
  exact ⟨x i,h,k⟩

theorem imageMinimumDegreeTwo {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ u, ∃ v w, D u v ∧ D u w ∧ v ≠ w := by
  classical
  intro missing u
  have sep := imageNeighborhoodAntichain one sym loopless rev a f hom onto missing
  obtain ⟨z,uz,gap⟩ := missing u
  obtain ⟨v,uv,_⟩ := sep u z uz
  apply Classical.byContradiction
  intro bad
  have leaf (w) (e : D u w) : w = v :=
    Classical.byContradiction (fun ne => bad ⟨w,v,e,uv,ne⟩)
  have back (w) (e : D v w) : w = u := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,ut,wt⟩ := sep u w (Ne.symm ne)
    rw [leaf t ut] at wt
    exact wt (rev _ _ e)
  let pair := fun w => w = u ∨ w = v
  have closed (x y) (e : D x y) : pair x → pair y := by
    rintro (rfl | rfl)
    · exact Or.inr (leaf _ e)
    · exact Or.inl (back _ e)
  have same (x) (hx : Reach E a x) : pair (f x) ↔ pair (f a) := by
    induction hx with
    | start => exact Iff.rfl
    | step prev e ih =>
      have d := hom _ _ e
      exact ⟨fun h => ih.mp (closed _ _ (rev _ _ d) h),fun h => closed _ _ d (ih.mpr h)⟩
  obtain ⟨b,hb,eb⟩ := onto u
  obtain ⟨c,hc,ec⟩ := onto z
  have hz := (same c hc).mpr ((same b hb).mp (Or.inl eb))
  rw [ec] at hz
  rcases hz with h | h
  · exact uz h.symm
  · exact gap (h.symm ▸ uv)

theorem degreeTwoUniqueCenter {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ u v w, (∀ z, D u z → z = v ∨ z = w) →
      ∀ x, D x v → D x w → x = u := by
  classical
  intro missing u v w only x xv xw
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,uz,xz⟩ := imageNeighborhoodAntichain one sym loopless rev a f hom onto
    missing u x (Ne.symm ne)
  rcases only z uz with rfl | rfl
  · exact xz xv
  · exact xz xw

theorem squareForcesExternalPair {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    ∀ u x v w, u ≠ x → ¬ D u x → D u v → D u w → D x v → D x w →
      ∃ z t, z ≠ t ∧ D u z ∧ D x t ∧ ¬ D x z ∧ ¬ D u t ∧
        (∀ r, r = z ∨ r = t → r ≠ u ∧ r ≠ x ∧ r ≠ v ∧ r ≠ w) := by
  intro missing u x v w ne gap uv uw xv xw
  obtain ⟨z,uz,xz⟩ := imageNeighborhoodAntichain one sym loopless rev a f hom onto
    missing u x ne
  obtain ⟨t,xt,ut⟩ := imageNeighborhoodAntichain one sym loopless rev a f hom onto
    missing x u (Ne.symm ne)
  refine ⟨z,t,fun e => xz (e.symm ▸ xt),uz,xt,xz,ut,?_⟩
  rintro r (rfl | rfl)
  · exact ⟨fun e => loopless u (e ▸ uz),fun e => gap (e ▸ uz),
      fun e => xz (e.symm ▸ xv),fun e => xz (e.symm ▸ xw)⟩
  · exact ⟨fun e => gap (rev _ _ (e ▸ xt)),fun e => loopless x (e ▸ xt),
      fun e => ut (e.symm ▸ uv),fun e => ut (e.symm ▸ uw)⟩

theorem triangleFreeSquareWitnesses {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u x v w, u ≠ x → v ≠ w → D u v → D u w → D x v → D x w →
      ∃ z t p q, z ≠ t ∧ p ≠ q ∧ z ≠ p ∧ z ≠ q ∧ t ≠ p ∧ t ≠ q ∧
        D u z ∧ D x t ∧ D v p ∧ D w q ∧
        (∀ r, r = z ∨ r = t ∨ r = p ∨ r = q →
          r ≠ u ∧ r ≠ x ∧ r ≠ v ∧ r ≠ w) := by
  intro missing tri u x v w ux vw uv uw xv xw
  have ext := squareForcesExternalPair one sym loopless rev a f hom onto missing
  obtain ⟨z,t,zt,uz,xt,_,_,out⟩ :=
    ext u x v w ux (tri _ _ _ uv (rev _ _ xv)) uv uw xv xw
  obtain ⟨p,q,pq,vp,wq,_,_,out'⟩ :=
    ext v w u x vw (tri _ _ _ (rev _ _ uv) uw)
      (rev _ _ uv) (rev _ _ xv) (rev _ _ uw) (rev _ _ xw)
  have sep {i j k l} (ij : D i j) (ik : D i k) (jl : D j l) : k ≠ l := by
    intro eq
    subst l
    exact tri _ _ _ ij jl ik
  refine ⟨z,t,p,q,zt,pq,sep uv uz vp,sep uw uz wq,sep xv xt vp,sep xw xt wq,
    uz,xt,vp,wq,?_⟩
  intro r h
  rcases h with h | h | h
  · exact out r (.inl h)
  · exact out r (.inr h)
  · obtain ⟨i,j,k,l⟩ := out' r h
    exact ⟨k,l,i,j⟩

theorem triangleFreeSquareSize {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u x v w, u ≠ x → v ≠ w → D u v → D u w → D x v → D x w →
      ∃ xs : List U, xs.Nodup ∧ xs.length = 8 ∧
        ∀ y ∈ xs, D u y ∨ D x y ∨ D v y ∨ D w y := by
  intro missing tri u x v w ux vw uv uw xv xw
  obtain ⟨z,t,p,q,zt,pq,zp,zq,tp,tq,uz,xt,vp,wq,out⟩ :=
    triangleFreeSquareWitnesses one sym loopless rev a f hom onto missing tri
      u x v w ux vw uv uw xv xw
  have diff (i j) (h : D i j) : i ≠ j := by
    intro e
    subst j
    exact loopless i h
  obtain ⟨zu,zx,zv,zw⟩ := out z (by simp)
  obtain ⟨tu,tx,tv,tw⟩ := out t (by simp)
  obtain ⟨pu,px,pv,pw⟩ := out p (by simp)
  obtain ⟨qu,qx,qv,qw⟩ := out q (by simp)
  refine ⟨[z,t,p,q,u,x,v,w],?_,rfl,?_⟩
  · simp [List.nodup_cons,zt,pq,zp,zq,tp,tq,zu,zx,zv,zw,tu,tx,tv,tw,
      pu,px,pv,pw,qu,qx,qv,qw,ux,vw,diff _ _ uv,diff _ _ uw,diff _ _ xv,diff _ _ xw]
  · intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl uz
    · exact .inr (.inl xt)
    · exact .inr (.inr (.inl vp))
    · exact .inr (.inr (.inr wq))
    · exact .inr (.inr (.inl (rev _ _ uv)))
    · exact .inr (.inr (.inl (rev _ _ xv)))
    · exact .inl uv
    · exact .inl uw

theorem triangleFreeSquarePrivateNeighbors {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u x v w, u ≠ x → v ≠ w → D u v → D u w → D x v → D x w →
      ∃ z t p q, ∀ i j, (i = u ∨ i = x ∨ i = v ∨ i = w) →
        (j = z ∨ j = t ∨ j = p ∨ j = q) →
        (D i j ↔ (i = u ∧ j = z) ∨ (i = x ∧ j = t) ∨
          (i = v ∧ j = p) ∨ (i = w ∧ j = q)) := by
  intro missing tri u x v w ux vw uv uw xv xw
  have ext := squareForcesExternalPair one sym loopless rev a f hom onto missing
  obtain ⟨z,t,_,uz,xt,xz,ut,_⟩ :=
    ext u x v w ux (tri _ _ _ uv (rev _ _ xv)) uv uw xv xw
  obtain ⟨p,q,_,vp,wq,wp,vq,_⟩ :=
    ext v w u x vw (tri _ _ _ (rev _ _ uv) uw)
      (rev _ _ uv) (rev _ _ xv) (rev _ _ uw) (rev _ _ xw)
  refine ⟨z,t,p,q,?_⟩
  intro i j row col
  constructor
  · intro edge
    rcases row with rfl | rfl | rfl | rfl <;> rcases col with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact False.elim (ut edge)
    · exact False.elim (tri _ _ _ uv vp edge)
    · exact False.elim (tri _ _ _ uw wq edge)
    · exact False.elim (xz edge)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact False.elim (tri _ _ _ xv vp edge)
    · exact False.elim (tri _ _ _ xw wq edge)
    · exact False.elim (tri _ _ _ uv edge uz)
    · exact False.elim (tri _ _ _ xv edge xt)
    · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    · exact False.elim (vq edge)
    · exact False.elim (tri _ _ _ uw edge uz)
    · exact False.elim (tri _ _ _ xw edge xt)
    · exact False.elim (wp edge)
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> assumption

theorem extendTwoEdgePath {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u x v, u ≠ x → D u v → D x v →
      ∃ z t, [z,u,v,x,t].Nodup ∧ D z u ∧ D u v ∧ D v x ∧ D x t ∧
        ¬ D z v ∧ ¬ D z x ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D v t := by
  intro missing tri u x v ux uv xv
  have gap := tri _ _ _ uv (rev _ _ xv)
  have sep := imageNeighborhoodAntichain one sym loopless rev a f hom onto missing
  obtain ⟨z,uz,xz⟩ := sep u x ux
  obtain ⟨t,xt,ut⟩ := sep x u (Ne.symm ux)
  have zt : z ≠ t := fun e => xz (e.symm ▸ xt)
  have zu : z ≠ u := fun e => loopless u (e ▸ uz)
  have zx : z ≠ x := fun e => gap (e ▸ uz)
  have zv : z ≠ v := fun e => xz (e.symm ▸ xv)
  have tu : t ≠ u := fun e => gap (rev _ _ (e ▸ xt))
  have tx : t ≠ x := fun e => loopless x (e ▸ xt)
  have tv : t ≠ v := fun e => ut (e.symm ▸ uv)
  have diff (i j) (e : D i j) : i ≠ j := by
    intro eq
    subst j
    exact loopless i e
  refine ⟨z,t,?_,rev _ _ uz,uv,rev _ _ xv,xt,tri _ _ _ (rev _ _ uz) uv,
    fun e => xz (rev _ _ e),gap,ut,tri _ _ _ (rev _ _ xv) xt⟩
  simp [List.nodup_cons,zt,zu,zx,zv,ux,diff _ _ uv,diff _ _ (rev _ _ xv),
    Ne.symm tu,Ne.symm tx,Ne.symm tv]

theorem squarePathOrPentagon {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u x v w, u ≠ x → v ≠ w → D u v → D u w → D x v → D x w →
      ∃ z t, [z,u,v,x,t].Nodup ∧ D z u ∧ D u v ∧ D v x ∧ D x t ∧
        ¬ D z v ∧ ¬ D z x ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D v t := by
  intro missing tri u x v _ ux _ uv _ xv _
  exact extendTwoEdgePath one sym loopless rev a f hom onto missing tri u x v ux uv xv

theorem centeredPathOrPentagon {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ v, ∃ u x z t, [z,u,v,x,t].Nodup ∧ D z u ∧ D u v ∧ D v x ∧ D x t ∧
      ¬ D z v ∧ ¬ D z x ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D v t := by
  intro missing tri v
  obtain ⟨u,x,vu,vx,ne⟩ := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing v
  exact ⟨u,x,extendTwoEdgePath one sym loopless rev a f hom onto missing tri
    u x v ne (rev _ _ vu) (rev _ _ vx)⟩

theorem edgePathOrPentagon {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u v, D u v → ∃ x z t, [z,u,v,x,t].Nodup ∧
      D z u ∧ D u v ∧ D v x ∧ D x t ∧
      ¬ D z v ∧ ¬ D z x ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D v t := by
  intro missing tri u v uv
  obtain ⟨x,y,vx,vy,ne⟩ := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing v
  have extend := extendTwoEdgePath one sym loopless rev a f hom onto missing tri
  by_cases h : u = x
  · subst x
    exact ⟨y,extend u y v ne uv (rev _ _ vy)⟩
  · exact ⟨x,extend u x v h uv (rev _ _ vx)⟩

theorem extendThreeEdgePath {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ i j k l, [i,j,k,l].Nodup → D i j → D j k → D k l →
      ∃ m, [i,j,k,l,m].Nodup ∧ D l m ∧ ¬ D j m ∧ ¬ D k m := by
  intro missing tri i j k l distinct ij jk kl
  simp [List.nodup_cons] at distinct
  obtain ⟨⟨ij',ik',il'⟩,⟨jk',jl'⟩,kl'⟩ := distinct
  obtain ⟨m,lm,jm⟩ := imageNeighborhoodAntichain one sym loopless rev a f hom onto
    missing l j (Ne.symm jl')
  have im : i ≠ m := fun e => jm (e ▸ rev _ _ ij)
  have jm' : j ≠ m := fun e => tri _ _ _ jk kl (rev _ _ (e.symm ▸ lm))
  have km : k ≠ m := fun e => jm (e ▸ jk)
  have lm' : l ≠ m := fun e => loopless l (e.symm ▸ lm)
  refine ⟨m,?_,lm,jm,tri _ _ _ kl lm⟩
  simp [List.nodup_cons,ij',ik',il',jk',jl',kl',im,jm',km,lm']

theorem extendFourEdgePath {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ h i j k l, [h,i,j,k,l].Nodup → D i j → D j k → D k l → ¬ D h l →
      ∃ m, [h,i,j,k,l,m].Nodup ∧ D l m ∧ ¬ D j m ∧ ¬ D k m := by
  intro missing tri h i j k l distinct ij jk kl hl
  obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
  obtain ⟨m,nd,lm,jm,km⟩ := extendThreeEdgePath one sym loopless rev a f hom onto
    missing tri i j k l tail ij jk kl
  have hm : h ≠ m := fun eq => hl (eq.symm ▸ rev _ _ lm)
  refine ⟨m,List.nodup_cons.mpr ⟨?_,nd⟩,lm,jm,km⟩
  simp at fresh
  simp [fresh.1,fresh.2.1,fresh.2.2.1,fresh.2.2.2,hm]

theorem edgePentagonOrSix {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u v, D u v → ∃ x z t, [z,u,v,x,t].Nodup ∧
      D z u ∧ D v x ∧ D x t ∧ ¬ D z v ∧ ¬ D z x ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D v t ∧
      (D z t ∨ ∃ m, [z,u,v,x,t,m].Nodup ∧ D t m ∧ ¬ D v m ∧ ¬ D x m) := by
  classical
  intro missing tri u v uv
  obtain ⟨x,z,t,nd,zu,_,vx,xt,zv,zx,ux,ut,vt⟩ :=
    edgePathOrPentagon one sym loopless rev a f hom onto missing tri u v uv
  refine ⟨x,z,t,nd,zu,vx,xt,zv,zx,ux,ut,vt,?_⟩
  by_cases close : D z t
  · exact .inl close
  · exact .inr (extendFourEdgePath one sym loopless rev a f hom onto missing tri
      z u v x t nd uv vx xt close)

theorem edgeShortCycleOrInducedSix {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ u v, D u v → ∃ x z t, [z,u,v,x,t].Nodup ∧ D z u ∧ D v x ∧ D x t ∧
      ¬ D z v ∧ ¬ D z x ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D v t ∧
      (D z t ∨ ∃ m, [z,u,v,x,t,m].Nodup ∧ D t m ∧ ¬ D z t ∧ ¬ D v m ∧ ¬ D x m ∧
        ((D u m ∧ ¬ D z m) ∨ (¬ D u m ∧ D z m) ∨ (¬ D u m ∧ ¬ D z m))) := by
  classical
  intro missing tri u v uv
  obtain ⟨x,z,t,nd,zu,vx,xt,zv,zx,ux,ut,vt,alt⟩ :=
    edgePentagonOrSix one sym loopless rev a f hom onto missing tri u v uv
  refine ⟨x,z,t,nd,zu,vx,xt,zv,zx,ux,ut,vt,?_⟩
  by_cases close : D z t
  · exact .inl close
  obtain ⟨m,fresh,tm,vm,xm⟩ := alt.resolve_left close
  refine .inr ⟨m,fresh,tm,close,vm,xm,?_⟩
  by_cases chord : D u m
  · exact .inl ⟨chord,tri _ _ _ zu chord⟩
  · exact .inr (Or.imp (fun h => ⟨chord,h⟩) (fun h => ⟨chord,h⟩) (Classical.em (D z m)))

-- Extend past an arbitrary prefix whose vertices miss the endpoint.
theorem extendPathPastPrefix {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ (pre : List U) i j k l, (pre ++ [i,j,k,l]).Nodup →
      D i j → D j k → D k l → (∀ h ∈ pre, ¬ D h l) →
      ∃ m, (pre ++ [i,j,k,l,m]).Nodup ∧ D l m ∧ ¬ D j m ∧ ¬ D k m := by
  intro missing tri pre i j k l nd ij jk kl avoid
  induction pre with
  | nil =>
    exact extendThreeEdgePath one sym loopless rev a f hom onto missing tri i j k l nd ij jk kl
  | cons h pre ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    obtain ⟨m,fresh,lm,jm,km⟩ := ih nd.2 (fun z hz => avoid z (List.mem_cons_of_mem _ hz))
    have hm : h ≠ m := fun eq => avoid h (by simp) (eq.symm ▸ rev _ _ lm)
    refine ⟨m,List.nodup_cons.mpr ⟨?_,fresh⟩,lm,jm,km⟩
    simpa [hm] using nd.1

-- A maximal simple path must close a cycle of length at least five
-- at its endpoint, even when the last four vertices have a chord.
theorem maximalPathEndpointChord {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ (pre : List U) i j k l, (pre ++ [i,j,k,l]).Nodup →
      D i j → D j k → D k l →
      (∀ m, D l m → m ∈ pre ++ [i,j,k,l]) →
      ∃ h ∈ pre, D l h ∧ ¬ D j h ∧ ¬ D k h := by
  intro missing tri pre i j k l nd ij jk kl maximal
  have tail : [i,j,k,l].Nodup := by
    clear maximal
    induction pre with
    | nil => exact nd
    | cons h pre ih => exact ih (List.nodup_cons.mp nd).2
  obtain ⟨m,fresh,lm,jm,km⟩ := extendThreeEdgePath one sym loopless rev a f hom onto
    missing tri i j k l tail ij jk kl
  have out : m ∉ [i,j,k,l] := by
    simp [List.nodup_cons] at fresh
    simp [Ne.symm fresh.1.2.2.2, Ne.symm fresh.2.1.2.2,
      Ne.symm fresh.2.2.1.2, Ne.symm fresh.2.2.2]
  exact ⟨m,(List.mem_append.mp (maximal m lm)).resolve_right out,lm,jm,km⟩

-- A bipartite image excludes the five-cycle forced by a singleton prefix.
theorem bipartiteMaximalPrefix {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ (color : U → Bool), (∀ x y, D x y → color x ≠ color y) →
    ∀ (pre : List U) i j k l, (pre ++ [i,j,k,l]).Nodup →
      D i j → D j k → D k l →
      (∀ m, D l m → m ∈ pre ++ [i,j,k,l]) →
      (∀ h, pre = [h] → D h i) → 2 ≤ pre.length := by
  intro missing tri color proper pre i j k l nd ij jk kl maximal link
  obtain ⟨h,mem,lh,_,_⟩ := maximalPathEndpointChord one sym loopless rev a f hom onto
    missing tri pre i j k l nd ij jk kl maximal
  cases pre with
  | nil => simp at mem
  | cons x xs =>
    cases xs with
    | cons y ys => simp
    | nil =>
      simp at mem
      subst x
      have two (u v w : Bool) (uv : u ≠ v) (vw : v ≠ w) : u = w := by
        cases u <;> cases v <;> cases w <;> first | rfl | exact False.elim (uv rfl) | exact False.elim (vw rfl)
      have hj := two _ _ _ (proper _ _ (link h rfl)) (proper _ _ ij)
      have jl := two _ _ _ (proper _ _ jk) (proper _ _ kl)
      exact False.elim (proper _ _ lh (hj.trans jl).symm)

-- At the minimum length the endpoint chord closes the entire path.
theorem bipartiteSixClosure {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ (color : U → Bool), (∀ x y, D x y → color x ≠ color y) →
    ∀ g h i j k l, [g,h,i,j,k,l].Nodup →
      D g h → D h i → D i j → D j k → D k l →
      (∀ m, D l m → m ∈ [g,h,i,j,k,l]) → D l g ∧ ¬ D j g ∧ ¬ D k g := by
  intro missing tri color proper g h i j k l nd _ hi ij jk kl maximal
  obtain ⟨z,mem,lz,jz,kz⟩ := maximalPathEndpointChord one sym loopless rev a f hom onto
    missing tri [g,h] i j k l nd ij jk kl maximal
  simp at mem
  rcases mem with rfl | rfl
  · exact ⟨lz,jz,kz⟩
  · have two (u v w : Bool) (uv : u ≠ v) (vw : v ≠ w) : u = w := by
      cases u <;> cases v <;> cases w <;> first | rfl | exact False.elim (uv rfl) | exact False.elim (vw rfl)
    have hj := two _ _ _ (proper _ _ hi) (proper _ _ ij)
    have jl := two _ _ _ (proper _ _ jk) (proper _ _ kl)
    exact False.elim (proper _ _ lz (hj.trans jl).symm)

-- Only odd cycles of length five matter at this path length.
theorem pentagonFreeSixClosure {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ g h i j k l, [g,h,i,j,k,l].Nodup →
      D g h → D h i → D i j → D j k → D k l →
      (∀ m, D l m → m ∈ [g,h,i,j,k,l]) → D l g ∧ ¬ D j g ∧ ¬ D k g := by
  intro missing tri noFive g h i j k l nd _ hi ij jk kl maximal
  obtain ⟨z,mem,lz,jz,kz⟩ := maximalPathEndpointChord one sym loopless rev a f hom onto
    missing tri [g,h] i j k l nd ij jk kl maximal
  simp at mem
  rcases mem with rfl | rfl
  · exact ⟨lz,jz,kz⟩
  · exact False.elim (noFive _ _ _ _ _ (List.nodup_cons.mp nd).2 hi ij jk kl lz)

-- A spanning six-vertex path closes and all three antipodal
-- chords are forbidden. The other chords create triangles.
theorem pentagonFreeSpanningSix {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ g h i j k l, [g,h,i,j,k,l].Nodup →
      D g h → D h i → D i j → D j k → D k l →
      (∀ m, m ∈ [g,h,i,j,k,l]) → D l g ∧ ¬ D j g ∧ ¬ D k h ∧ ¬ D l i := by
  intro missing tri noFive g h i j k l nd gh hi ij jk kl span
  have close := pentagonFreeSixClosure one sym loopless rev a f hom onto missing tri noFive
  obtain ⟨lg,jg,_⟩ := close g h i j k l nd gh hi ij jk kl (fun m _ => span m)
  have rotate (u v w x y z : U) (d : [u,v,w,x,y,z].Nodup)
      (all : ∀ m, m ∈ [u,v,w,x,y,z]) :
      [v,w,x,y,z,u].Nodup ∧ ∀ m, m ∈ [v,w,x,y,z,u] := by
    have perm : [u,v,w,x,y,z].Perm [v,w,x,y,z,u] :=
      (List.perm_middle (a := u) (l₁ := [v,w,x,y,z]) (l₂ := [])).symm
    exact ⟨perm.nodup_iff.mp d, fun m => perm.mem_iff.mp (all m)⟩
  obtain ⟨d1,s1⟩ := rotate _ _ _ _ _ _ nd span
  obtain ⟨d2,s2⟩ := rotate _ _ _ _ _ _ d1 s1
  exact ⟨lg,jg,(close h i j k l g d1 hi ij jk kl lg (fun m _ => s1 m)).2.1,
    (close i j k l g h d2 ij jk kl lg gh (fun m _ => s2 m)).2.1⟩

theorem bipartiteSpanningSix {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    ∀ (color : U → Bool), (∀ x y, D x y → color x ≠ color y) →
    ∀ g h i j k l, [g,h,i,j,k,l].Nodup →
      D g h → D h i → D i j → D j k → D k l →
      (∀ m, m ∈ [g,h,i,j,k,l]) → D l g ∧ ¬ D j g ∧ ¬ D k h ∧ ¬ D l i := by
  intro missing tri color proper
  apply pentagonFreeSpanningSix one sym loopless rev a f hom onto missing tri
  intro u v w x y _ uv vw wx xy yu
  have two (i j k : Bool) (ij : i ≠ j) (jk : j ≠ k) : i = k := by
    cases i <;> cases j <;> cases k <;> first | rfl | exact False.elim (ij rfl) | exact False.elim (jk rfl)
  have uw := two _ _ _ (proper _ _ uv) (proper _ _ vw)
  have wy := two _ _ _ (proper _ _ wx) (proper _ _ xy)
  exact proper _ _ yu (uw.trans wy).symm

-- The spanning path determines the endpoint neighborhood exactly.
theorem pentagonFreeSixNeighbors {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ g h i j k l, [g,h,i,j,k,l].Nodup →
      D g h → D h i → D i j → D j k → D k l →
      (∀ m, m ∈ [g,h,i,j,k,l]) → ∀ m, D l m ↔ m = g ∨ m = k := by
  intro missing tri noFive g h i j k l nd gh hi ij jk kl span m
  obtain ⟨lg,_,_,li⟩ := pentagonFreeSpanningSix one sym loopless rev a f hom onto
    missing tri noFive g h i j k l nd gh hi ij jk kl span
  constructor
  · intro lm
    have mem := span m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact False.elim (tri _ _ _ lg gh lm)
    · exact False.elim (li lm)
    · exact False.elim (tri _ _ _ jk kl (rev _ _ lm))
    · exact .inr rfl
    · exact False.elim (loopless _ lm)
  · rintro (rfl | rfl)
    · exact lg
    · exact rev _ _ kl

-- A cover by at most six vertices forces an induced spanning
-- six-cycle through each prescribed edge, without a path hypothesis.
theorem smallImageSixCycle {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ cover : List U, cover.length ≤ 6 → (∀ y, y ∈ cover) →
    ∀ u v, D u v → ∃ z x t m, [z,u,v,x,t,m].Nodup ∧
      (∀ y, y ∈ [z,u,v,x,t,m]) ∧ D z u ∧ D v x ∧ D x t ∧ D t m ∧ D m z ∧
      ¬ D z v ∧ ¬ D z x ∧ ¬ D z t ∧ ¬ D u x ∧ ¬ D u t ∧ ¬ D u m ∧
      ¬ D v t ∧ ¬ D v m ∧ ¬ D x m := by
  intro missing tri noFive cover small all u v uv
  obtain ⟨x,z,t,nd,zu,vx,xt,zv,zx,ux,ut,vt,alt⟩ :=
    edgeShortCycleOrInducedSix one sym loopless rev a f hom onto missing tri u v uv
  have openPath : ¬ D z t := fun e =>
    noFive z u v x t nd zu uv vx xt (rev _ _ e)
  obtain ⟨m,fresh,tm,zt,vm,xm,_⟩ := alt.resolve_left openPath
  have span (y : U) : y ∈ [z,u,v,x,t,m] := by
    apply Classical.byContradiction
    intro miss
    have seven := List.nodup_cons.mpr ⟨miss,fresh⟩
    have size := seven.length_le_of_subset (l₂ := cover) (fun {w} _ => all w)
    change 7 ≤ cover.length at size
    omega
  obtain ⟨mz,_,_,_⟩ := pentagonFreeSpanningSix one sym loopless rev a f hom onto
    missing tri noFive z u v x t m fresh zu uv vx xt tm span
  exact ⟨z,x,t,m,fresh,span,zu,vx,xt,tm,mz,zv,zx,zt,ux,ut,fun e => tri _ _ _ mz zu (rev _ _ e),vt,vm,xm⟩

theorem branchingImageSeven {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ u v w y, D u v → D u w → D u y → v ≠ w → v ≠ y → w ≠ y →
      7 ≤ cover.length := by
  intro missing tri noFive cover all u v w y uv uw uy vw vy wy
  by_cases small : cover.length ≤ 6
  · obtain ⟨z,x,t,m,_,span,_,_,_,_,_,_,_,_,ux,ut,um,_⟩ :=
      smallImageSixCycle one sym loopless rev a f hom onto missing tri noFive cover small all u v uv
    have unique : ∀ b, D u b → v ≠ b → b = z := by
      intro b ub vb
      have mem := span b
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with e | e | e | e | e | e
      · exact e
      · exact False.elim (loopless u (e ▸ ub))
      · exact False.elim (vb e.symm)
      · exact False.elim (ux (e ▸ ub))
      · exact False.elim (ut (e ▸ ub))
      · exact False.elim (um (e ▸ ub))
    exact False.elim (wy ((unique w uw vw).trans (unique y uy vy).symm))
  · omega

theorem imageDegreeBound {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ u v, D u v → ∀ ns : List U, ns.Nodup → (∀ w ∈ ns, D u w) →
      ns.length + 4 ≤ cover.length := by
  intro missing tri noFive cover all u v uv ns unique adj
  obtain ⟨x,z,t,nd,zu,vx,xt,_,_,ux,ut,_,alt⟩ :=
    edgeShortCycleOrInducedSix one sym loopless rev a f hom onto missing tri u v uv
  have openPath : ¬ D z t := fun e =>
    noFive z u v x t nd zu uv vx xt (rev _ _ e)
  obtain ⟨m,fresh,tm,_⟩ := alt.resolve_left openPath
  have um : ¬ D u m := fun e =>
    noFive u v x t m fresh.tail uv vx xt tm (rev _ _ e)
  have absent : ∀ w, ¬ D u w → w ∉ ns := fun w h mem => h (adj w mem)
  have four : (u :: x :: t :: m :: ns).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at fresh ⊢
    have := absent u (loopless u)
    have := absent x ux
    have := absent t ut
    have := absent m um
    grind
  have bound := four.length_le_of_subset (l₂ := cover) (fun {w} _ => all w)
  simpa using bound

theorem imageEdgeWitnesses {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ u v, D u v → ∀ left right : List U, left.Nodup → right.Nodup →
      (∀ w ∈ left, D u w) → (∀ w ∈ right, D v w) →
      ∃ t m, D t m ∧ ¬ D u t ∧ ¬ D v t ∧ ¬ D u m ∧ ¬ D v m ∧
        (t :: m :: (left ++ right)).Nodup := by
  intro missing tri noFive u v uv left right hl hr dl dr
  obtain ⟨x,z,t,nd,zu,vx,xt,_,_,_,ut,vt,alt⟩ :=
    edgeShortCycleOrInducedSix one sym loopless rev a f hom onto missing tri u v uv
  have openPath : ¬ D z t := fun e =>
    noFive z u v x t nd zu uv vx xt (rev _ _ e)
  obtain ⟨m,fresh,tm,_,vm,_⟩ := alt.resolve_left openPath
  have um : ¬ D u m := fun e =>
    noFive u v x t m fresh.tail uv vx xt tm (rev _ _ e)
  have both : (left ++ right).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨hl,hr,fun w l y r e => tri u v y uv (dr y r) (e ▸ dl w l)⟩
  have extra : (t :: m :: (left ++ right)).Nodup := by
    have ne : t ≠ m := fun e => loopless m (e ▸ tm)
    simp only [List.nodup_cons,List.mem_cons,List.mem_append]
    exact ⟨by grind, by grind, both⟩
  exact ⟨t,m,tm,ut,vt,um,vm,extra⟩

theorem imageEdgeDegreeBound {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ u v, D u v → ∀ left right : List U, left.Nodup → right.Nodup →
      (∀ w ∈ left, D u w) → (∀ w ∈ right, D v w) →
      left.length + right.length + 2 ≤ cover.length := by
  intro missing tri noFive cover all u v uv left right hl hr dl dr
  obtain ⟨t,m,tm,ut,vt,um,vm,extra⟩ := imageEdgeWitnesses one sym loopless rev a f hom onto
    missing tri noFive u v uv left right hl hr dl dr
  simpa using extra.length_le_of_subset (l₂ := cover) (fun {w} _ => all w)

theorem saturatedEdgeComplement {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ u v, D u v → ∀ left right : List U, left.Nodup → right.Nodup →
      (∀ w ∈ left, D u w) → (∀ w ∈ right, D v w) →
      cover.length ≤ left.length + right.length + 2 →
      ∃ t m, D t m ∧ ∀ w, (¬ D u w ∧ ¬ D v w) ↔ (w = t ∨ w = m) := by
  intro missing tri noFive cover all u v uv left right hl hr dl dr small
  obtain ⟨t,m,tm,ut,vt,um,vm,extra⟩ := imageEdgeWitnesses one sym loopless rev a f hom onto
    missing tri noFive u v uv left right hl hr dl dr
  refine ⟨t,m,tm,?_⟩
  intro w
  constructor
  · rintro ⟨uw,vw⟩
    by_cases eq : w = t ∨ w = m
    · exact eq
    have miss : w ∉ t :: m :: (left ++ right) := by
      simp only [List.mem_cons,List.mem_append]
      grind
    have longer := (List.nodup_cons.mpr ⟨miss,extra⟩).length_le_of_subset
      (l₂ := cover) (fun {y} _ => all y)
    simp only [List.length_cons,List.length_append] at longer
    omega
  · rintro (rfl | rfl)
    · exact ⟨ut,vt⟩
    · exact ⟨um,vm⟩

theorem edgeComplementBipartite {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ u v, D u v → ∀ c d, (∀ w, (¬ D u w ∧ ¬ D v w) → w = c ∨ w = d) →
      ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j := by
  classical
  intro missing tri noFive u v uv c d comp
  obtain ⟨x,z,t,nd,zu,vx,xt,_,_,_,ut,vt,alt⟩ :=
    edgeShortCycleOrInducedSix one sym loopless rev a f hom onto missing tri u v uv
  have openPath : ¬ D z t := fun e =>
    noFive z u v x t nd zu uv vx xt (rev _ _ e)
  obtain ⟨m,fresh,tm,_,vm,_⟩ := alt.resolve_left openPath
  have um : ¬ D u m := fun e =>
    noFive u v x t m fresh.tail uv vx xt tm (rev _ _ e)
  have ne : t ≠ m := fun e => loopless m (e ▸ tm)
  have ct := comp t ⟨ut,vt⟩
  have cm := comp m ⟨um,vm⟩
  have sides (w : U) : (D u w ∨ w = t) ∨ (D v w ∨ w = m) := by
    by_cases uw : D u w
    · exact .inl (.inl uw)
    by_cases vw : D v w
    · exact .inr (.inl vw)
    have := comp w ⟨uw,vw⟩
    grind
  have independent (a b c d : U) (ab : D a b) (bc : D b c) (cd : D c d)
      (ad : ¬ D a d) (i j : U) (hi : D a i ∨ i = d) (hj : D a j ∨ j = d) : ¬ D i j := by
    have forbid (w : U) (aw : D a w) (wd : D w d) : False := by
      have distinct : [a,b,c,d,w].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil]
        have ac := tri a b c ab bc
        have bd := tri b c d bc cd
        have dc := rev _ _ cd
        have dw := rev _ _ wd
        have wa := rev _ _ aw
        grind
      exact noFive a b c d w distinct ab bc cd (rev _ _ wd) (rev _ _ aw)
    intro ij
    rcases hi with ai | ei <;> rcases hj with aj | ej
    · exact tri a i j ai ij aj
    · exact forbid i ai (ej ▸ ij)
    · exact forbid j aj (ei ▸ rev _ _ ij)
    · exact loopless d (by simpa [ei,ej] using ij)
  refine ⟨fun w => decide (D u w ∨ w = t),?_⟩
  intro i j ij eq
  have same : (D u i ∨ i = t) ↔ (D u j ∨ j = t) := by
    simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp eq)
  by_cases hi : D u i ∨ i = t
  · exact independent u v x t uv vx xt ut i j hi (same.mp hi) ij
  · exact independent v x t m vx xt tm vm i j ((sides i).resolve_left hi)
      ((sides j).resolve_left (fun h => hi (same.mpr h))) ij

theorem nonBipartiteEdgeObstruction {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ u v, D u v → ∃ t m w, D t m ∧ [t,m,w].Nodup ∧
      ∀ y ∈ [t,m,w], ¬ D u y ∧ ¬ D v y := by
  intro missing tri noFive bad u v uv
  obtain ⟨t,m,tm,ut,vt,um,vm,_⟩ := imageEdgeWitnesses one sym loopless rev a f hom onto
    missing tri noFive u v uv [] [] (by simp) (by simp) (by simp) (by simp)
  apply Classical.byContradiction
  intro deny
  apply bad
  apply edgeComplementBipartite one sym loopless rev a f hom onto missing tri noFive u v uv t m
  intro w hw
  apply Classical.byContradiction
  intro distinct
  have ne : t ≠ m := fun e => loopless m (e ▸ tm)
  apply deny
  refine ⟨t,m,w,tm,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil]
    grind
  · intro y hy
    simp only [List.mem_cons,List.not_mem_nil] at hy
    grind

theorem saturatedEdgeBipartite {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ u v, D u v → ∀ left right : List U, left.Nodup → right.Nodup →
      (∀ w ∈ left, D u w) → (∀ w ∈ right, D v w) →
      cover.length ≤ left.length + right.length + 2 →
      ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j := by
  classical
  intro missing tri noFive cover all u v uv left right hl hr dl dr small
  obtain ⟨c,d,_,comp⟩ := saturatedEdgeComplement one sym loopless rev a f hom onto
    missing tri noFive cover all u v uv left right hl hr dl dr small
  exact edgeComplementBipartite one sym loopless rev a f hom onto missing tri noFive u v uv c d
    (fun w => (comp w).mp)

theorem nonBipartiteDegreeSum {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ u v, D u v → ∀ left right : List U, left.Nodup → right.Nodup →
      (∀ w ∈ left, D u w) → (∀ w ∈ right, D v w) →
      left.length + right.length + 3 ≤ cover.length := by
  intro missing tri noFive bad cover all u v uv left right hl hr dl dr
  by_cases small : cover.length ≤ left.length + right.length + 2
  · exact False.elim (bad (saturatedEdgeBipartite one sym loopless rev a f hom onto
      missing tri noFive cover all u v uv left right hl hr dl dr small))
  · omega

theorem nonBipartiteDistantEdge {U : Type} {D : U → U → Prop}
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u) :
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ u, ∃ p q, D p q ∧ ∀ w, D u w →
      p ≠ u ∧ q ≠ u ∧ ¬ D w p ∧ ¬ D w q := by
  classical
  intro tri noFive bad u
  let near := fun x => x = u ∨ ∃ w, D u w ∧ D w x
  have separate (x y : U) (xy : D x y) (nx : near x) (ny : near y) : False := by
    rcases nx with rfl | ⟨w,uw,wx⟩
    · rcases ny with rfl | ⟨v,xv,vy⟩
      · exact loopless _ xy
      · exact tri _ _ _ xv vy xy
    rcases ny with rfl | ⟨v,uv,vy⟩
    · exact tri _ _ _ uw wx (rev _ _ xy)
    have ux := tri _ _ _ uw wx
    have uy := tri _ _ _ uv vy
    have wv : w ≠ v := by
      intro e
      exact tri _ _ _ wx xy (e.symm ▸ vy)
    have nd : [u,w,x,y,v].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil]
      have wu := rev _ _ uw
      have vu := rev _ _ uv
      have yv := rev _ _ vy
      grind
    exact noFive u w x y v nd uw wx xy (rev _ _ vy) (rev _ _ uv)
  apply Classical.byContradiction
  intro deny
  apply bad
  refine ⟨fun x => decide (near x),?_⟩
  intro x y xy eq
  have same : near x ↔ near y := by
    simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp eq)
  by_cases nx : near x
  · exact separate x y xy nx (same.mp nx)
  have ny := mt same.mpr nx
  exact deny ⟨x,y,xy,fun w uw =>
    ⟨fun e => nx (.inl e),fun e => ny (.inl e),
      fun e => nx (.inr ⟨w,uw,e⟩),fun e => ny (.inr ⟨w,uw,e⟩)⟩⟩

theorem nonBipartiteBranchDegree {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ i, ∀ ns : List U, ns.Nodup → (∀ w ∈ ns, D i w) → 3 ≤ ns.length →
      ns.length + 6 ≤ cover.length := by
  intro missing tri noFive bad cover all i ns nd adj large
  match ns with
  | [] | [_] | [_,_] => simp at large
  | j :: k :: y :: tail =>
    have ij := adj j (by simp)
    have ik := adj k (by simp)
    have iy := adj y (by simp)
    have ne : j ≠ k := by simp at nd; grind
    have different : ¬ (y = j ∨ y = k) := by simp at nd; grind
    have sep := imageNeighborhoodAntichain one sym loopless rev a f hom onto missing
    obtain ⟨r,jr,kr⟩ := sep j k ne
    obtain ⟨s,ks,ys⟩ := sep k y (fun e => different (.inr e.symm))
    obtain ⟨t,yt,jt⟩ := sep y j (fun e => different (.inl e))
    obtain ⟨p,q,pq,far⟩ := nonBipartiteDistantEdge loopless rev tri noFive bad i
    obtain ⟨pi,qi,jp,jq⟩ := far j ij
    obtain ⟨_,_,kp,kq⟩ := far k ik
    obtain ⟨_,_,yp,yq⟩ := far y iy
    have ip : ¬ D i p := fun h => (far p h).2.2.2 pq
    have iq : ¬ D i q := fun h => (far q h).2.2.1 (rev _ _ pq)
    have ir := tri _ _ _ ij jr
    have is' := tri _ _ _ ik ks
    have it := tri _ _ _ iy yt
    have ji := rev _ _ ij
    have ki := rev _ _ ik
    have yi := rev _ _ iy
    let ns := j :: k :: y :: tail
    have absent (b : U) (h : ¬ D i b) : b ∉ ns := fun mem => h (adj b mem)
    have six : (i :: r :: s :: t :: p :: q :: ns).Nodup := by
      have ni := absent i (loopless i)
      have nr := absent r ir
      have ns' := absent s is'
      have nt := absent t it
      have np := absent p ip
      have nq := absent q iq
      have base : ns.Nodup := nd
      simp only [List.nodup_cons,List.mem_cons]
      grind
    have bound := six.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
    exact bound

theorem nonBipartiteFourNeighbors {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ i, ∀ ns : List U, ns.Nodup → (∀ w ∈ ns, D i w) → 4 ≤ ns.length →
      ns.length + 7 ≤ cover.length := by
  intro missing tri noFive bad cover all i ns nd adj large
  match ns with
  | [] | [_] | [_,_] | [_,_,_] => simp at large
  | j :: k :: y :: z :: tail =>
    have ij := adj j (by simp)
    have ik := adj k (by simp)
    have iy := adj y (by simp)
    have ne : j ≠ k := by simp at nd; grind
    have different : ¬ (y = j ∨ y = k) := by simp at nd; grind
    have sep := imageNeighborhoodAntichain one sym loopless rev a f hom onto missing
    obtain ⟨r,jr,kr⟩ := sep j k ne
    obtain ⟨s,ks,ys⟩ := sep k y (fun e => different (.inr e.symm))
    obtain ⟨t,yt,jt⟩ := sep y j (fun e => different (.inl e))
    obtain ⟨p,q,pq,far⟩ := nonBipartiteDistantEdge loopless rev tri noFive bad i
    obtain ⟨pi,qi,jp,jq⟩ := far j ij
    obtain ⟨_,_,kp,kq⟩ := far k ik
    obtain ⟨_,_,yp,yq⟩ := far y iy
    have ip : ¬ D i p := fun h => (far p h).2.2.2 pq
    have iq : ¬ D i q := fun h => (far q h).2.2.1 (rev _ _ pq)
    have ir := tri _ _ _ ij jr
    have is' := tri _ _ _ ik ks
    have it := tri _ _ _ iy yt
    have ji := rev _ _ ij
    have ki := rev _ _ ik
    have yi := rev _ _ iy
    let ns := j :: k :: y :: z :: tail
    have absent (b : U) (h : ¬ D i b) : b ∉ ns := fun mem => h (adj b mem)
    have six : (i :: r :: s :: t :: p :: q :: ns).Nodup := by
      have ni := absent i (loopless i)
      have nr := absent r ir
      have ns' := absent s is'
      have nt := absent t it
      have np := absent p ip
      have nq := absent q iq
      have base : ns.Nodup := nd
      simp only [List.nodup_cons,List.mem_cons]
      grind
    by_cases small : cover.length ≤ ns.length + 6
    · have span (w : U) : w ∈ i :: r :: s :: t :: p :: q :: ns := by
        apply Classical.byContradiction
        intro miss
        have bound := (List.nodup_cons.mpr ⟨miss,six⟩).length_le_of_subset
          (l₂ := cover) (fun {_} _ => all _)
        simp only [List.length_cons] at bound
        omega
      have distinguishes (b c : U) (ib : D i b) (ic : D i c) (bc : b ≠ c) :
          (D b r ∧ ¬ D c r) ∨ (D b s ∧ ¬ D c s) ∨ (D b t ∧ ¬ D c t) := by
        obtain ⟨w,bw,cw⟩ := sep b c bc
        have iw := tri _ _ _ ib bw
        have out := absent w iw
        have mem := span w
        have ci := rev _ _ ic
        obtain ⟨_,_,bp,bq⟩ := far b ib
        simp only [List.mem_cons] at mem
        grind (ematch := 0)
      have iz := adj z (by simp)
      simp only [List.nodup_cons,List.mem_cons] at nd
      have hjk := distinguishes j k ij ik (by grind (ematch := 0))
      have hjy := distinguishes j y ij iy (by grind (ematch := 0))
      have hjz := distinguishes j z ij iz (by grind (ematch := 0))
      have hkj := distinguishes k j ik ij (by grind (ematch := 0))
      have hky := distinguishes k y ik iy (by grind (ematch := 0))
      have hkz := distinguishes k z ik iz (by grind (ematch := 0))
      have hyj := distinguishes y j iy ij (by grind (ematch := 0))
      have hyk := distinguishes y k iy ik (by grind (ematch := 0))
      have hyz := distinguishes y z iy iz (by grind (ematch := 0))
      have hzj := distinguishes z j iz ij (by grind (ematch := 0))
      have hzk := distinguishes z k iz ik (by grind (ematch := 0))
      have hzy := distinguishes z y iz iy (by grind (ematch := 0))
      grind (ematch := 0)
    · change ns.length + 7 ≤ cover.length
      omega

set_option maxHeartbeats 500000 in
theorem smallNonBipartiteCycle {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    cover.length ≤ 8 → ∀ u v, D u v → ∃ z x t m w,
      [z,u,v,x,t,m,w].Nodup ∧ (∀ y, y ∈ [z,u,v,x,t,m,w]) ∧
      D z u ∧ D v x ∧ D x t ∧ D t m ∧ D m w ∧ D w z ∧
      (∀ i j k, j ≠ k → D i j → D i k → ∀ y, D i y → y = j ∨ y = k) := by
  classical
  intro missing tri noFive bad cover all small u v uv
  have two := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing
  have exactTwo (i j k : U) (ne : j ≠ k) (ij : D i j) (ik : D i k)
      (y : U) (iy : D i y) : y = j ∨ y = k := by
    apply Classical.byContradiction
    intro different
    have bound := nonBipartiteBranchDegree one sym loopless rev a f hom onto
      missing tri noFive bad cover all i [j,k,y] (by simp; grind)
      (by intro b hb; simp at hb; grind) (by simp)
    simp at bound
    omega
  obtain ⟨x,z,t,nd,zu,vx,xt,_,_,_,ut,vt,alt⟩ :=
    edgeShortCycleOrInducedSix one sym loopless rev a f hom onto missing tri u v uv
  have openPath : ¬ D z t := fun e => noFive z u v x t nd zu uv vx xt (rev _ _ e)
  obtain ⟨m,fresh,tm,_⟩ := alt.resolve_left openPath
  have outside : ∃ w, ¬ D u w ∧ ¬ D v w ∧ w ≠ t ∧ w ≠ m := by
    apply Classical.byContradiction
    intro deny
    apply bad
    apply edgeComplementBipartite one sym loopless rev a f hom onto missing tri noFive u v uv t m
    intro w hw
    by_cases e : w = t
    · exact Or.inl e
    exact Or.inr (Classical.byContradiction fun f => deny ⟨w,hw.1,hw.2,e,f⟩)
  obtain ⟨w,uw,vw,wt,wm⟩ := outside
  have wu : w ≠ u := fun e => vw (e.symm ▸ rev _ _ uv)
  have wv : w ≠ v := fun e => uw (e.symm ▸ uv)
  have wz : w ≠ z := fun e => uw (e.symm ▸ rev _ _ zu)
  have wx : w ≠ x := fun e => vw (e.symm ▸ vx)
  have seven : [z,u,v,x,t,m,w].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at fresh ⊢
    grind
  have span (y : U) : y ∈ [z,u,v,x,t,m,w] := by
    apply Classical.byContradiction
    intro miss
    have full (b : U) : b ∈ [y,z,u,v,x,t,m,w] := by
      apply Classical.byContradiction
      intro out
      have nine := (List.nodup_cons.mpr ⟨out,List.nodup_cons.mpr ⟨miss,seven⟩⟩).length_le_of_subset
        (l₂ := cover) (fun {_} _ => all _)
      change 9 ≤ cover.length at nine
      omega
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at seven miss
    have ou := exactTwo u z v (by grind) (rev _ _ zu) uv
    have ov := exactTwo v u x (by grind) (rev _ _ uv) vx
    have ox := exactTwo x v t (by grind) (rev _ _ vx) xt
    have ot := exactTwo t x m (by grind) (rev _ _ xt) tm
    have outsideEnds (b c : U) (bc : D b c) (h : b = w ∨ b = y) :
        c = z ∨ c = m ∨ c = w ∨ c = y := by
      have mem := full c
      have cb := rev _ _ bc
      simp only [List.mem_cons,List.not_mem_nil] at mem
      have nu : c ≠ u := by intro e; subst c; have := ou b cb; grind (ematch := 0)
      have nv : c ≠ v := by intro e; subst c; have := ov b cb; grind (ematch := 0)
      have nx : c ≠ x := by intro e; subst c; have := ox b cb; grind (ematch := 0)
      have nt : c ≠ t := by intro e; subst c; have := ot b cb; grind (ematch := 0)
      grind (ematch := 0)
    have both (b c : U) (h : (b = w ∧ c = y) ∨ (b = y ∧ c = w)) :
        D b c ∧ (D b z ∨ D b m) := by
      obtain ⟨p,q,bp,bq,pq⟩ := two b
      have ep := outsideEnds b p bp (by grind)
      have eq := outsideEnds b q bq (by grind)
      have bb := loopless b
      have bz : D b z ∨ D b m := by grind
      by_cases e : D b c
      · exact ⟨e,bz⟩
      have bm : D b m := by grind
      have zb := rev _ _ (show D b z by grind)
      obtain ⟨r,s,cr,cs,rs⟩ := two c
      have er := outsideEnds c r cr (by grind)
      have es := outsideEnds c s cs (by grind)
      have cc := loopless c
      have cb : ¬ D c b := fun f => e (rev _ _ f)
      have zc := rev _ _ (show D c z by grind)
      have := exactTwo z u b (by grind) zu zb c zc
      grind
    obtain ⟨wy,hw⟩ := both w y (by simp)
    obtain ⟨yw,hy⟩ := both y w (by simp)
    have nz : D y z → ¬ D w z := fun h => tri _ _ _ wy h
    have nm : D w m → ¬ D y m := fun h => tri _ _ _ yw h
    have cols : (D w z ∧ D y m) ∨ (D y z ∧ D w m) := by grind
    have cycle (b c : U) (h : (b = w ∧ c = y) ∨ (b = y ∧ c = w))
        (bz : D b z) (cm : D c m) (bc : D b c) : False := by
      have oz := exactTwo z u b (by grind) zu (rev _ _ bz)
      have om := exactTwo m t c (by grind) (rev _ _ tm) (rev _ _ cm)
      have ob := exactTwo b z c (by grind) bz bc
      have oc := exactTwo c m b (by grind) cm (rev _ _ bc)
      apply bad
      refine ⟨fun i => decide (i = z ∨ i = v ∨ i = t ∨ i = c),?_⟩
      intro i j ij eq
      have same : (i = z ∨ i = v ∨ i = t ∨ i = c) ↔ (j = z ∨ j = v ∨ j = t ∨ j = c) := by
        simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp eq)
      have mem := full i
      simp only [List.mem_cons,List.not_mem_nil] at mem
      have casesI : i = z ∨ i = u ∨ i = v ∨ i = x ∨ i = t ∨ i = m ∨ i = b ∨ i = c := by grind (ematch := 0)
      rcases casesI with e | e | e | e | e | e | e | e <;> subst i
      · have := oz j ij
        grind (ematch := 0)
      · have := ou j ij
        grind (ematch := 0)
      · have := ov j ij
        grind (ematch := 0)
      · have := ox j ij
        grind (ematch := 0)
      · have := ot j ij
        grind (ematch := 0)
      · have := om j ij
        grind (ematch := 0)
      · have := ob j ij
        grind (ematch := 0)
      · have := oc j ij
        grind (ematch := 0)
    rcases cols with h | h
    · exact cycle w y (by simp) h.1 h.2 wy
    · exact cycle y w (by simp) h.1 h.2 yw
  have ends (y : U) (wy : D w y) : y = z ∨ y = m := by
    have mem := span y
    have yw := rev _ _ wy
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at fresh
    have ww := loopless w
    have nx : ¬ D x w := fun e => (exactTwo x v t (by grind) (rev _ _ vx) xt w e).elim wv wt
    have nt : ¬ D t w := fun e => (exactTwo t x m (by grind) (rev _ _ xt) tm w e).elim wx wm
    simp at mem
    grind
  obtain ⟨p,q,wp,wq,pq⟩ := two w
  have ep := ends p wp
  have eq := ends q wq
  exact ⟨z,x,t,m,w,seven,span,zu,vx,xt,tm,rev _ _ (by grind),by grind,exactTwo⟩

theorem nonBipartiteSquareSize {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ u x v w, u ≠ x → v ≠ w → D u v → D u w → D x v → D x w →
      ∀ cover : List U, (∀ y, y ∈ cover) → 10 ≤ cover.length := by
  classical
  intro missing tri noFive bad u x v w ux vw uv uw xv xw cover all
  obtain ⟨xs,nd,len,near⟩ := triangleFreeSquareSize one sym loopless rev a f hom onto
    missing tri u x v w ux vw uv uw xv xw
  by_cases small : 10 ≤ cover.length
  · exact small
  have unique (b c : U) (hb : b ∉ xs) (hc : c ∉ xs) : b = c := by
    apply Classical.byContradiction
    intro ne
    have both : (b :: c :: xs).Nodup := by simp [ne,hb,hc,nd]
    have bound := both.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
    simp only [List.length_cons,len] at bound
    omega
  have outside (i j k l : U) (ik : D i k) (il : D i l)
      (span : ∀ y ∈ xs, D i y ∨ D j y ∨ D k y ∨ D l y) :
      ∃ b, b ∉ xs ∧ ∃ a, D j a ∧ D a b := by
    obtain ⟨p,q,pq,far⟩ := nonBipartiteDistantEdge loopless rev tri noFive bad i
    obtain ⟨_,_,kp,kq⟩ := far k ik
    obtain ⟨_,_,lp,lq⟩ := far l il
    have ip : ¬ D i p := fun h => (far p h).2.2.2 pq
    have iq : ¬ D i q := fun h => (far q h).2.2.1 (rev _ _ pq)
    have jp : p ∈ xs → D j p := fun h => by have := span p h; grind
    have jq : q ∈ xs → D j q := fun h => by have := span q h; grind
    by_cases hp : p ∈ xs
    · exact ⟨q,fun h => tri j p q (jp hp) pq (jq h),p,jp hp,pq⟩
    · refine ⟨p,hp,?_⟩
      have hq : q ∈ xs := by
        apply Classical.byContradiction
        intro miss
        exact loopless q ((unique p q hp miss) ▸ pq)
      exact ⟨q,jq hq,rev _ _ pq⟩

  obtain ⟨b,hb,r,xr,rb⟩ := outside u x v w uv uw near
  obtain ⟨c,hc,t,wt,tc⟩ := outside v w u x (rev _ _ uv) (rev _ _ xv)
    (fun y h => by have := near y h; grind)
  have e := unique b c hb hc
  subst c
  have br := rev _ _ rb
  have rx := rev _ _ xr
  have wx := rev _ _ xw
  have xt := tri _ _ _ xw wt
  have wr := tri _ _ _ wx xr
  have xb := tri _ _ _ xr rb
  have wb := tri _ _ _ wt tc
  have distinct : [x,w,t,b,r].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil]
    grind
  exact False.elim (noFive x w t b r distinct xw wt tc br rx)

theorem nonBipartiteAdjacentBranches {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) →
    ∀ i j k y r z, [j,k,y].Nodup → [i,r,z].Nodup →
      D i j → D i k → D i y → D j r → D j z → 10 ≤ cover.length := by
    intro missing tri noFive bad cover all i j k y r z nd other ij ik iy jr jz
    by_cases big : 10 ≤ cover.length
    · exact big
    have sep := imageNeighborhoodAntichain one sym loopless rev a f hom onto missing
    have kj : k ≠ j := by simp at nd; grind
    have yj : y ≠ j := by simp at nd; grind
    obtain ⟨s,ks,js⟩ := sep k j kj
    obtain ⟨t,yt,jt⟩ := sep y j yj
    have ys : ¬ D y s := fun h =>
      big (nonBipartiteSquareSize one sym loopless rev a f hom onto missing tri noFive bad
        k y i s (by simp at nd; grind) (by intro e; subst s; exact js (rev _ _ ij))
        (rev _ _ ik) ks (rev _ _ iy) h cover all)
    have iz := tri _ _ _ ij jz
    have adj : ∀ b ∈ [j,k,y], D i b := by simp; grind
    simp only [List.nodup_cons,List.mem_cons] at other
    obtain ⟨p,q,pq,far⟩ := nonBipartiteDistantEdge loopless rev tri noFive bad i
    obtain ⟨pi,qi,jp,jq⟩ := far j ij
    obtain ⟨_,_,kp,kq⟩ := far k ik
    obtain ⟨_,_,yp,yq⟩ := far y iy
    have ip : ¬ D i p := fun h => (far p h).2.2.2 pq
    have iq : ¬ D i q := fun h => (far q h).2.2.1 (rev _ _ pq)
    have ir := tri _ _ _ ij jr
    have is' := tri _ _ _ ik ks
    have it := tri _ _ _ iy yt
    have ji := rev _ _ ij
    have ki := rev _ _ ik
    have yi := rev _ _ iy
    let ns := [j,k,y]
    have absent (b : U) (h : ¬ D i b) : b ∉ ns := fun mem => h (adj b mem)
    have ten : (i :: r :: z :: s :: t :: p :: q :: ns).Nodup := by
      have ni := absent i (loopless i)
      have nz := absent z iz
      have nr := absent r ir
      have ns' := absent s is'
      have nt := absent t it
      have np := absent p ip
      have nq := absent q iq
      have base : ns.Nodup := nd
      simp only [List.nodup_cons,List.mem_cons]
      grind
    have bound := ten.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
    exact bound

theorem nonBipartiteCoverNineNeighbors {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧
        D j p ∧ D k q ∧ D y r ∧
        (∀ z, D j z → z = i ∨ z = p) ∧
        (∀ z, D k z → z = i ∨ z = q) ∧
        (∀ z, D y z → z = i ∨ z = r) ∧
        cover.length = 9 := by
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  have two := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing
  have sep := imageNeighborhoodAntichain one sym loopless rev a f hom onto missing
  have jky : [j,k,y].Nodup := (List.nodup_cons.mp nd).2
  have neighborOther : ∀ u, D i u → ∃ p, p ≠ i ∧ D u p := by
    intro u iu
    obtain ⟨v,w,uv,uw,vw⟩ := two u
    by_cases hv : v = i
    · refine ⟨w,?_,uw⟩
      intro hw
      exact vw (hv.trans hw.symm)
    · exact ⟨v,hv,uv⟩
  have exactAt : ∀ u v w p, [u,v,w].Nodup →
      D i u → D i v → D i w → p ≠ i → D u p →
      ∀ z, D u z → z = i ∨ z = p := by
    intro u v w p nduvw iu iv iw pne iup z uz
    by_cases zi : z = i
    · exact Or.inl zi
    by_cases zp : z = p
    · exact Or.inr zp
    have hznd : [i,p,z].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
      · simp [Ne.symm pne,Ne.symm zi]
      · simp [Ne.symm zp]
    have big := nonBipartiteAdjacentBranches one sym loopless rev a f hom onto
      missing tri noFive bad cover all i u v w p z nduvw hznd iu iv iw iup uz
    omega
  obtain ⟨p,pne,jp⟩ := neighborOther j ij
  obtain ⟨q,qne,kq⟩ := neighborOther k ik
  obtain ⟨r,rne,yr⟩ := neighborOther y iy
  have degj := exactAt j k y p jky ij ik iy pne jp
  have kjy : [k,j,y].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at jky ⊢
    grind
  have degk := exactAt k j y q kjy ik ij iy qne kq
  have yjk : [y,j,k].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at jky ⊢
    grind
  have degr := exactAt y j k r yjk iy ij ik rne yr
  have jk_ne : j ≠ k := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at jky
    grind
  have jy_ne : j ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at jky
    grind
  have ky_ne : k ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at jky
    grind
  have pq : p ≠ q := by
    intro hpq
    subst q
    obtain ⟨w,jw,kw⟩ := sep j k jk_ne
    rcases degj w jw with rfl | rfl
    · exact kw (rev _ _ ik)
    · exact kw kq
  have pr : p ≠ r := by
    intro hpr
    subst r
    obtain ⟨w,jw,yw⟩ := sep j y jy_ne
    rcases degj w jw with rfl | rfl
    · exact yw (rev _ _ iy)
    · exact yw yr
  have qr : q ≠ r := by
    intro hqr
    subst r
    obtain ⟨w,kw,yw⟩ := sep k y ky_ne
    rcases degk w kw with rfl | rfl
    · exact yw (rev _ _ iy)
    · exact yw yr
  have pi : p ≠ i := pne
  have pj : p ≠ j := fun e => loopless j (e ▸ jp)
  have pk : p ≠ k := fun e => (tri j i k (rev _ _ ij) ik) (e ▸ jp)
  have py : p ≠ y := fun e => (tri j i y (rev _ _ ij) iy) (e ▸ jp)
  have qi : q ≠ i := qne
  have qj : q ≠ j := fun e => (tri k i j (rev _ _ ik) ij) (e ▸ kq)
  have qk : q ≠ k := fun e => loopless k (e ▸ kq)
  have qy : q ≠ y := fun e => (tri k i y (rev _ _ ik) iy) (e ▸ kq)
  have ri : r ≠ i := rne
  have rj : r ≠ j := fun e => (tri y i j (rev _ _ iy) ij) (e ▸ yr)
  have rk : r ≠ k := fun e => (tri y i k (rev _ _ iy) ik) (e ▸ yr)
  have ry : r ≠ y := fun e => loopless y (e ▸ yr)
  have allNodup : [i,j,k,y,p,q,r].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
    grind
  have tight : 9 ≤ cover.length :=
    nonBipartiteBranchDegree one sym loopless rev a f hom onto missing tri noFive bad
      cover all i [j,k,y] jky (by intro w hw; simp at hw; grind) (by simp)
  refine ⟨p,q,r,allNodup,jp,kq,yr,degj,degk,degr,?_⟩
  omega

theorem nonBipartiteCoverNineBranchNonadjacent {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧ D j p ∧ D k q ∧ D y r ∧
        ¬ D p q ∧ ¬ D p r ∧ ¬ D q r := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,_,_,_,_⟩ :=
    nonBipartiteCoverNineNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have sep := seven
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at sep
  have npq : ¬ D p q := by
    intro h
    have pq : p ≠ q := fun e => loopless p (e ▸ h)
    have hnd : [i,j,p,q,k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    exact (noFive i j p q k hnd ij jp h (rev _ _ kq)) (rev _ _ ik)
  have npr : ¬ D p r := by
    intro h
    have pr : p ≠ r := fun e => loopless p (e ▸ h)
    have hnd : [i,j,p,r,y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    exact (noFive i j p r y hnd ij jp h (rev _ _ yr)) (rev _ _ iy)
  have nqr : ¬ D q r := by
    intro h
    have qr : q ≠ r := fun e => loopless q (e ▸ h)
    have hnd : [i,k,q,r,y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    exact (noFive i k q r y hnd ik kq h (rev _ _ yr)) (rev _ _ iy)
  exact ⟨p,q,r,seven,jp,kq,yr,npq,npr,nqr⟩

theorem nonBipartiteCoverNineNeighborRestrictions {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧ D j p ∧ D k q ∧ D y r ∧
        (∀ z, D p z → z = j ∨ z ∉ [i,j,k,y,p,q,r]) ∧
        (∀ z, D q z → z = k ∨ z ∉ [i,j,k,y,p,q,r]) ∧
        (∀ z, D r z → z = y ∨ z ∉ [i,j,k,y,p,q,r]) ∧
        cover.length = 9 := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,degj,degk,degr,len9⟩ :=
    nonBipartiteCoverNineNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have npq : ¬ D p q := by
    intro h
    have pq : p ≠ q := fun e => loopless p (e ▸ h)
    have hnd : [i,j,p,q,k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven ⊢
      grind
    exact (noFive i j p q k hnd ij jp h (rev _ _ kq)) (rev _ _ ik)
  have npr : ¬ D p r := by
    intro h
    have pr : p ≠ r := fun e => loopless p (e ▸ h)
    have hnd : [i,j,p,r,y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven ⊢
      grind
    exact (noFive i j p r y hnd ij jp h (rev _ _ yr)) (rev _ _ iy)
  have nqr : ¬ D q r := by
    intro h
    have qr : q ≠ r := fun e => loopless q (e ▸ h)
    have hnd : [i,k,q,r,y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven ⊢
      grind
    exact (noFive i k q r y hnd ik kq h (rev _ _ yr)) (rev _ _ iy)
  have nd7 := seven
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd7
  have restrictP : ∀ z, D p z → z = j ∨ z ∉ [i,j,k,y,p,q,r] := by
    intro z pz
    by_cases zj : z = j
    · exact Or.inl zj
    apply Or.inr
    intro zmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at zmem
    rcases zmem with hz | hz | hz | hz | hz | hz | hz
    · subst z; exact (tri i j p ij jp) (rev _ _ pz)
    · exact zj hz
    · subst z; have h := degk p (rev _ _ pz); grind
    · subst z; have h := degr p (rev _ _ pz); grind
    · subst z; exact loopless p pz
    · subst z; exact npq pz
    · subst z; exact npr pz
  have restrictQ : ∀ z, D q z → z = k ∨ z ∉ [i,j,k,y,p,q,r] := by
    intro z qz
    by_cases zk : z = k
    · exact Or.inl zk
    apply Or.inr
    intro zmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at zmem
    rcases zmem with hz | hz | hz | hz | hz | hz | hz
    · subst z; exact (tri i k q ik kq) (rev _ _ qz)
    · subst z; have h := degj q (rev _ _ qz); grind
    · exact zk hz
    · subst z; have h := degr q (rev _ _ qz); grind
    · subst z; exact npq (rev _ _ qz)
    · subst z; exact loopless q qz
    · subst z; exact nqr qz
  have restrictR : ∀ z, D r z → z = y ∨ z ∉ [i,j,k,y,p,q,r] := by
    intro z rz
    by_cases zy : z = y
    · exact Or.inl zy
    apply Or.inr
    intro zmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at zmem
    rcases zmem with hz | hz | hz | hz | hz | hz | hz
    · subst z; exact (tri i y r iy yr) (rev _ _ rz)
    · subst z; have h := degj r (rev _ _ rz); grind
    · subst z; have h := degk r (rev _ _ rz); grind
    · exact zy hz
    · subst z; exact npr (rev _ _ rz)
    · subst z; exact nqr (rev _ _ rz)
    · subst z; exact loopless r rz
  refine ⟨p,q,r,seven,jp,kq,yr,restrictP,restrictQ,restrictR,len9⟩

theorem nonBipartiteCoverNineOuterNeighbor {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧ D j p ∧ D k q ∧ D y r ∧
        (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z) ∧
        (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D q z) ∧
        (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D r z) ∧
        cover.length = 9 := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,restrictP,restrictQ,restrictR,len9⟩ :=
    nonBipartiteCoverNineNeighborRestrictions one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have two := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing
  have outer (u partner : U) (hup : D u partner)
      (restrict : ∀ z, D u z → z = partner ∨ z ∉ [i,j,k,y,p,q,r]) :
      ∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D u z := by
    obtain ⟨z,w,uz,uw,zw⟩ := two u
    by_cases hz : z = partner
    · refine ⟨w, ?_, uw⟩
      rcases restrict w uw with hwp | out
      · exact False.elim (zw (hz.trans hwp.symm))
      · exact out
    · refine ⟨z, ?_, uz⟩
      rcases restrict z uz with hzp | out
      · exact False.elim (hz hzp)
      · exact out
  exact ⟨p,q,r,seven,jp,kq,yr,outer p j (rev _ _ jp) restrictP,
    outer q k (rev _ _ kq) restrictQ,outer r y (rev _ _ yr) restrictR,len9⟩

theorem nonBipartiteCoverNineOuterCommon {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧ D j p ∧ D k q ∧ D y r ∧
        ((∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z ∧ D q z) ∨
         (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z ∧ D r z) ∨
         (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D q z ∧ D r z)) ∧
        cover.length = 9 := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,⟨zp,hzp,dpzp⟩,⟨zq,hzq,dqzq⟩,
    ⟨zr,hzr,drzr⟩,len9⟩ :=
    nonBipartiteCoverNineOuterNeighbor one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  by_cases epq : zp = zq
  · have dqzp : D q zp := by rwa [epq]
    exact ⟨p,q,r,seven,jp,kq,yr,Or.inl ⟨zp,hzp,dpzp,dqzp⟩,len9⟩
  by_cases epr : zp = zr
  · have drzp : D r zp := by rwa [epr]
    exact ⟨p,q,r,seven,jp,kq,yr,Or.inr (Or.inl ⟨zp,hzp,dpzp,drzp⟩),len9⟩
  by_cases eqr : zq = zr
  · have drzq : D r zq := by rwa [eqr]
    exact ⟨p,q,r,seven,jp,kq,yr,Or.inr (Or.inr ⟨zq,hzq,dqzq,drzq⟩),len9⟩
  exfalso
  have ten : (i :: j :: k :: y :: p :: q :: r :: zp :: zq :: zr :: []).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven hzp hzq hzr ⊢
    grind
  have bound := ten.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
  simp at bound
  omega

theorem nonBipartiteCoverNineOuterCommonNoncenter {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧ D j p ∧ D k q ∧ D y r ∧
        ((∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z ∧ D q z ∧ ¬ D i z) ∨
         (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z ∧ D r z ∧ ¬ D i z) ∨
         (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D q z ∧ D r z ∧ ¬ D i z)) ∧
        cover.length = 9 := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,common,len9⟩ :=
    nonBipartiteCoverNineOuterCommon one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have noI : ∀ z, z ∉ [i,j,k,y,p,q,r] → ¬ D i z := by
    intro z hz iz
    have list4 : [j,k,y,z].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven hz ⊢
      grind
    have adj4 : ∀ w ∈ [j,k,y,z], D i w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil] at hw
      grind
    have big := nonBipartiteFourNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all i [j,k,y,z] list4 adj4 (by simp)
    simp at big
    omega
  rcases common with ⟨z,hz,dpz,dqz⟩ | ⟨z,hz,dpz,drz⟩ | ⟨z,hz,dqz,drz⟩
  · exact ⟨p,q,r,seven,jp,kq,yr,Or.inl ⟨z,hz,dpz,dqz,noI z hz⟩,len9⟩
  · exact ⟨p,q,r,seven,jp,kq,yr,Or.inr (Or.inl ⟨z,hz,dpz,drz,noI z hz⟩),len9⟩
  · exact ⟨p,q,r,seven,jp,kq,yr,Or.inr (Or.inr ⟨z,hz,dqz,drz,noI z hz⟩),len9⟩

theorem nonBipartiteCoverNineOuterCommonCoreFree {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r, [i,j,k,y,p,q,r].Nodup ∧ D j p ∧ D k q ∧ D y r ∧
        ((∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z ∧ D q z ∧
            ¬ D i z ∧ ¬ D j z ∧ ¬ D k z ∧ ¬ D y z) ∨
         (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D p z ∧ D r z ∧
            ¬ D i z ∧ ¬ D j z ∧ ¬ D k z ∧ ¬ D y z) ∨
         (∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D q z ∧ D r z ∧
            ¬ D i z ∧ ¬ D j z ∧ ¬ D k z ∧ ¬ D y z)) ∧
        cover.length = 9 := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,common,len9⟩ :=
    nonBipartiteCoverNineOuterCommonNoncenter one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  obtain ⟨p',q',r',seven',jp',kq',yr',degj,degk,degy,_⟩ :=
    nonBipartiteCoverNineNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have pi : p ≠ i := by
    intro e
    rw [← e] at seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven
    exact seven.1 (by simp)
  have p'i : p' ≠ i := by
    intro e
    rw [← e] at seven'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven'
    exact seven'.1 (by simp)
  have p_eq : p = p' := by
    rcases degj p jp with h | h
    · exact False.elim (pi h)
    · exact h
  have q_eq : q = q' := by
    have qi : q ≠ i := by
      intro e
      rw [← e] at seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven
      exact seven.1 (by simp)
    rcases degk q kq with h | h
    · exact False.elim (qi h)
    · exact h
  have r_eq : r = r' := by
    have ri : r ≠ i := by
      intro e
      rw [← e] at seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at seven
      exact seven.1 (by simp)
    rcases degy r yr with h | h
    · exact False.elim (ri h)
    · exact h
  have coreFree (z : U) (hz : z ∉ [i,j,k,y,p,q,r])
      (diz : ¬ D i z) : ¬ D i z ∧ ¬ D j z ∧ ¬ D k z ∧ ¬ D y z := by
    have hzi : z ≠ i := fun e => hz (by simp [e])
    have hzj : z ≠ j := fun e => hz (by simp [e])
    have hzk : z ≠ k := fun e => hz (by simp [e])
    have hzy : z ≠ y := fun e => hz (by simp [e])
    have hzp : z ≠ p := fun e => hz (by simp [e])
    have hzq : z ≠ q := fun e => hz (by simp [e])
    have hzr : z ≠ r := fun e => hz (by simp [e])
    have nj : ¬ D j z := by
      intro h
      rcases degj z h with e | e
      · exact hzi e
      · rw [← p_eq] at e
        exact hzp e
    have nk : ¬ D k z := by
      intro h
      rcases degk z h with e | e
      · exact hzi e
      · rw [← q_eq] at e
        exact hzq e
    have ny : ¬ D y z := by
      intro h
      rcases degy z h with e | e
      · exact hzi e
      · rw [← r_eq] at e
        exact hzr e
    exact ⟨diz,nj,nk,ny⟩
  rcases common with ⟨z,hz,dpz,dqz,diz⟩ | ⟨z,hz,dpz,drz,diz⟩ | ⟨z,hz,dqz,drz,diz⟩
  · obtain ⟨ni,nj,nk,ny⟩ := coreFree z hz diz
    exact ⟨p,q,r,seven,jp,kq,yr,Or.inl ⟨z,hz,dpz,dqz,ni,nj,nk,ny⟩,len9⟩
  · obtain ⟨ni,nj,nk,ny⟩ := coreFree z hz diz
    exact ⟨p,q,r,seven,jp,kq,yr,Or.inr (Or.inl ⟨z,hz,dpz,drz,ni,nj,nk,ny⟩),len9⟩
  · obtain ⟨ni,nj,nk,ny⟩ := coreFree z hz diz
    exact ⟨p,q,r,seven,jp,kq,yr,Or.inr (Or.inr ⟨z,hz,dqz,drz,ni,nj,nk,ny⟩),len9⟩

theorem nonBipartiteCoverNineOuterThreeDegreeTwo {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y p q r z,
      [i,j,k,y,p,q,r].Nodup →
      D i j → D i k → D i y → D j p → D k q → D y r →
      z ∉ [i,j,k,y,p,q,r] → D p z → D q z → D r z →
      (∀ w, D p w → w = j ∨ w = z) ∧
      (∀ w, D q w → w = k ∨ w = z) ∧
      (∀ w, D r w → w = y ∨ w = z) ∧
      cover.length = 9 := by
  classical
  intro missing tri noFive bad cover all small i j k y p q r z seven ij ik iy jp kq yr hz dpz dqz drz
  have h1 := (List.nodup_cons.mp seven).2
  have h2 := (List.nodup_cons.mp h1).2
  have h3 := (List.nodup_cons.mp h2).2
  have h4 := (List.nodup_cons.mp h3).2
  have pqr : [p,q,r].Nodup := by simpa using h4
  have sub : ∀ x, x ∈ [p,q,r] → x ∈ [i,j,k,y,p,q,r] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  have znot : z ∉ [p,q,r] := fun hm => hz (sub z hm)
  have ndz : [z,p,q,r].Nodup := List.nodup_cons.mpr ⟨znot,pqr⟩
  obtain ⟨p',q',r',sevenZ,Dpp',Dqq',Drr',degp,degq,degr,len9⟩ :=
    nonBipartiteCoverNineNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small z p q r ndz (rev _ _ dpz) (rev _ _ dqz) (rev _ _ drz)
  have pj : p' = j := by
    have h := degp j (rev _ _ jp)
    rcases h with e | e
    · exact False.elim (hz (by simp [e]))
    · exact e.symm
  have qk : q' = k := by
    have h := degq k (rev _ _ kq)
    rcases h with e | e
    · exact False.elim (hz (by simp [e]))
    · exact e.symm
  have ry : r' = y := by
    have h := degr y (rev _ _ yr)
    rcases h with e | e
    · exact False.elim (hz (by simp [e]))
    · exact e.symm
  have degp' : ∀ w, D p w → w = j ∨ w = z := by
    intro w hw
    rcases degp w hw with e | e
    · exact Or.inr e
    · rw [pj] at e
      exact Or.inl e
  have degq' : ∀ w, D q w → w = k ∨ w = z := by
    intro w hw
    rcases degq w hw with e | e
    · exact Or.inr e
    · rw [qk] at e
      exact Or.inl e
  have degr' : ∀ w, D r w → w = y ∨ w = z := by
    intro w hw
    rcases degr w hw with e | e
    · exact Or.inr e
    · rw [ry] at e
      exact Or.inl e
  exact ⟨degp',degq',degr',len9⟩

theorem nonBipartiteCoverNineTipUniqueOuter {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y p q r z,
      [i,j,k,y,p,q,r].Nodup →
      D i j → D i k → D i y → D j p → D k q → D y r →
      (∀ w, D p w → w = j ∨ w ∉ [i,j,k,y,p,q,r]) →
      (∀ w, D q w → w = k ∨ w ∉ [i,j,k,y,p,q,r]) →
      (∀ w, D r w → w = y ∨ w ∉ [i,j,k,y,p,q,r]) →
      cover.length = 9 → z ∉ [i,j,k,y,p,q,r] → D p z →
      ∀ w, D p w → w = j ∨ w = z := by
  classical
  intro missing tri noFive bad cover all small i j k y p q r z seven ij ik iy jp kq yr
    restrictP restrictQ restrictR len9 hz dpz w dpw
  let sevenList := [i,j,k,y,p,q,r]
  have hz7 : z ∉ sevenList := by simpa [sevenList] using hz
  by_cases hwj : w = j
  · exact Or.inl hwj
  right
  have hw7 : w ∉ sevenList := by
    rcases restrictP w dpw with e | out
    · exact False.elim (hwj e)
    · simpa [sevenList] using out
  apply Classical.byContradiction
  intro hwz
  let L := [i,j,k,y,p,q,r,z,w]
  have Lnd : L.Nodup := by
    simp_all [eq_comm, L, sevenList, List.nodup_cons, List.mem_cons]
  have allNine (u : U) : u ∈ L := by
    apply Classical.byContradiction
    intro hu
    have nd10 : (u :: L).Nodup := List.nodup_cons.mpr ⟨by simpa using hu, Lnd⟩
    have bound := nd10.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
    simp [L] at bound
    omega
  have notCore (s : U) (hs : s ∉ sevenList) (dps : D p s) :
      ¬ D i s ∧ ¬ D j s ∧ ¬ D k s ∧ ¬ D y s := by
    have nd7 := seven
    simp only [sevenList, List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd7
    have nis : ¬ D i s := by
      intro his
      have list4 : [j,k,y,s].Nodup := by
        simp_all [eq_comm, sevenList, List.nodup_cons, List.mem_cons]
      have adj4 : ∀ u ∈ [j,k,y,s], D i u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have big := nonBipartiteFourNeighbors one sym loopless rev a f hom onto missing tri noFive bad
        cover all i [j,k,y,s] list4 adj4 (by simp)
      simp at big
      omega
    have njs : ¬ D j s := fun h => (tri j p s jp dps) h
    have nks : ¬ D k s := by
      intro hks
      have list5 : [i,j,p,s,k].Nodup := by
        simp_all [eq_comm, sevenList, List.nodup_cons, List.mem_cons]
      exact (noFive i j p s k list5 ij jp dps (rev _ _ hks)) (rev _ _ ik)
    have nys : ¬ D y s := by
      intro hys
      have list5 : [i,j,p,s,y].Nodup := by
        simp_all [eq_comm, sevenList, List.nodup_cons, List.mem_cons]
      exact (noFive i j p s y list5 ij jp dps (rev _ _ hys)) (rev _ _ iy)
    exact ⟨nis,njs,nks,nys⟩
  have coreZ := notCore z hz7 dpz
  have coreW := notCore w hw7 dpw
  have ne_ij : i ≠ j := by
    have nd := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
    grind
  have ne_ik : i ≠ k := by
    have nd := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
    grind
  have ne_iy : i ≠ y := by
    have nd := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
    grind
  have ne_pk : p ≠ k := by
    have nd := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
    grind
  have ne_py : p ≠ y := by
    have nd := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
    grind
  have ne_qy : q ≠ y := by
    have nd := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
    grind
  have toSeven (t partner : U)
      (rest : ∀ w, D t w → w = partner ∨ w ∉ sevenList)
      {u : U} (hu : u ∈ sevenList) (hne : u ≠ partner) : ¬ D t u := by
    intro h
    rcases rest u h with e | out
    · exact hne e
    · exact out hu
  have mem_i : i ∈ sevenList := by simp [sevenList]
  have mem_p : p ∈ sevenList := by simp [sevenList]
  have mem_q : q ∈ sevenList := by simp [sevenList]
  have np_i : ¬ D p i := toSeven p j restrictP mem_i ne_ij
  have nip : ¬ D i p := fun h => np_i (rev _ _ h)
  have nq_i : ¬ D q i := toSeven q k restrictQ mem_i ne_ik
  have niq : ¬ D i q := fun h => nq_i (rev _ _ h)
  have nr_i : ¬ D r i := toSeven r y restrictR mem_i ne_iy
  have nir : ¬ D i r := fun h => nr_i (rev _ _ h)
  have nqp : ¬ D q p := toSeven q k restrictQ mem_p ne_pk
  have npq : ¬ D p q := fun h => nqp (rev _ _ h)
  have nrp : ¬ D r p := toSeven r y restrictR mem_p ne_py
  have npr : ¬ D p r := fun h => nrp (rev _ _ h)
  have nrq : ¬ D r q := toSeven r y restrictR mem_q ne_qy
  have nqr : ¬ D q r := fun h => nrq (rev _ _ h)
  have noA : ∀ u v, (u = i ∨ u = p ∨ u = q ∨ u = r) →
      (v = i ∨ v = p ∨ v = q ∨ v = r) → ¬ D u v := by
    intro u v hu hv e
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl
    all_goals first | exact loopless _ e | grind
  have njk : ¬ D j k := tri j i k (rev _ _ ij) ik
  have njy : ¬ D j y := tri j i y (rev _ _ ij) iy
  have nky : ¬ D k y := tri k i y (rev _ _ ik) iy
  have nzw : ¬ D z w := fun h => (tri p z w dpz h) dpw
  have noB : ∀ u v, (u = j ∨ u = k ∨ u = y ∨ u = z ∨ u = w) →
      (v = j ∨ v = k ∨ v = y ∨ v = z ∨ v = w) → ¬ D u v := by
    intro u v hu hv e
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact loopless _ e
      | exact njk e | exact (fun h => njk (rev _ _ h)) e
      | exact njy e | exact (fun h => njy (rev _ _ h)) e
      | exact nky e | exact (fun h => nky (rev _ _ h)) e
      | exact coreZ.1 e | exact (fun h => coreZ.1 (rev _ _ h)) e
      | exact coreZ.2.1 e | exact (fun h => coreZ.2.1 (rev _ _ h)) e
      | exact coreZ.2.2.1 e | exact (fun h => coreZ.2.2.1 (rev _ _ h)) e
      | exact coreZ.2.2.2 e | exact (fun h => coreZ.2.2.2 (rev _ _ h)) e
      | exact coreW.1 e | exact (fun h => coreW.1 (rev _ _ h)) e
      | exact coreW.2.1 e | exact (fun h => coreW.2.1 (rev _ _ h)) e
      | exact coreW.2.2.1 e | exact (fun h => coreW.2.2.1 (rev _ _ h)) e
      | exact coreW.2.2.2 e | exact (fun h => coreW.2.2.2 (rev _ _ h)) e
      | exact nzw e | exact (fun h => nzw (rev _ _ h)) e
  have casesOf (u : U) (hu : u ∈ L) :
      (u = i ∨ u = p ∨ u = q ∨ u = r) ∨
      (u = j ∨ u = k ∨ u = y ∨ u = z ∨ u = w) := by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let A : U → Prop := fun u => u = i ∨ u = p ∨ u = q ∨ u = r
  let color : U → Bool := fun u => if A u then false else true
  have proper : ∀ x y, D x y → color x ≠ color y := by
    intro x v hxy
    have hx := casesOf x (allNine x)
    have hv := casesOf v (allNine v)
    by_cases xA : A x <;> by_cases vA : A v
    · exact False.elim (noA x v xA vA hxy)
    · simp [color, xA, vA]
    · simp [color, xA, vA]
    · have xB : x = j ∨ x = k ∨ x = y ∨ x = z ∨ x = w :=
        hx.resolve_left xA
      have vB : v = j ∨ v = k ∨ v = y ∨ v = z ∨ v = w :=
        hv.resolve_left vA
      exact False.elim (noB x v xB vB hxy)
  exact bad ⟨color, proper⟩

theorem nonBipartiteCoverNineOuterExactNeighbors {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r zP zQ zR,
        [i,j,k,y,p,q,r].Nodup ∧
        zP ∉ [i,j,k,y,p,q,r] ∧ zQ ∉ [i,j,k,y,p,q,r] ∧
        zR ∉ [i,j,k,y,p,q,r] ∧
        cover.length = 9 ∧ D j p ∧ D k q ∧ D y r ∧
        D p zP ∧ D q zQ ∧ D r zR ∧
        (∀ w, D p w ↔ w = j ∨ w = zP) ∧
        (∀ w, D q w ↔ w = k ∨ w = zQ) ∧
        (∀ w, D r w ↔ w = y ∨ w = zR) := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,seven,jp,kq,yr,restrictP,restrictQ,restrictR,len9⟩ :=
    nonBipartiteCoverNineNeighborRestrictions one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have two := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing
  have outer (u partner : U) (hup : D u partner)
      (restrict : ∀ z, D u z → z = partner ∨ z ∉ [i,j,k,y,p,q,r]) :
      ∃ z, z ∉ [i,j,k,y,p,q,r] ∧ D u z := by
    obtain ⟨z,w,uz,uw,zw⟩ := two u
    by_cases hz : z = partner
    · refine ⟨w, ?_, uw⟩
      rcases restrict w uw with hwp | out
      · exact False.elim (zw (hz.trans hwp.symm))
      · exact out
    · refine ⟨z, ?_, uz⟩
      rcases restrict z uz with hzp | out
      · exact False.elim (hz hzp)
      · exact out
  obtain ⟨zP,hzP,dpz⟩ := outer p j (rev _ _ jp) restrictP
  obtain ⟨zQ,hzQ,dqz⟩ := outer q k (rev _ _ kq) restrictQ
  obtain ⟨zR,hzR,drz⟩ := outer r y (rev _ _ yr) restrictR
  have hzQ' : zQ ∉ [i,k,j,y,q,p,r] := by
    simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzQ
  have hzR' : zR ∉ [i,y,k,j,r,q,p] := by
    simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzR
  have tipP : ∀ w, D p w → w = j ∨ w = zP :=
    nonBipartiteCoverNineTipUniqueOuter one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y p q r zP seven ij ik iy jp kq yr restrictP restrictQ restrictR len9 hzP dpz
  have restrictP' : ∀ w, D p w → w = j ∨ w ∉ [i,k,j,y,q,p,r] := by
    intro w h
    rcases restrictP w h with e | out
    · exact Or.inl e
    · exact Or.inr (by simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using out)
  have restrictQ' : ∀ w, D q w → w = k ∨ w ∉ [i,k,j,y,q,p,r] := by
    intro w h
    rcases restrictQ w h with e | out
    · exact Or.inl e
    · exact Or.inr (by simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using out)
  have restrictR' : ∀ w, D r w → w = y ∨ w ∉ [i,y,k,j,r,q,p] := by
    intro w h
    rcases restrictR w h with e | out
    · exact Or.inl e
    · exact Or.inr (by simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using out)
  have restrictQ'' : ∀ w, D q w → w = k ∨ w ∉ [i,y,k,j,r,q,p] := by
    intro w h
    rcases restrictQ w h with e | out
    · exact Or.inl e
    · exact Or.inr (by simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using out)
  have restrictR'' : ∀ w, D r w → w = y ∨ w ∉ [i,k,j,y,q,p,r] := by
    intro w h
    rcases restrictR w h with e | out
    · exact Or.inl e
    · exact Or.inr (by simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using out)
  have restrictP'' : ∀ w, D p w → w = j ∨ w ∉ [i,y,k,j,r,q,p] := by
    intro w h
    rcases restrictP w h with e | out
    · exact Or.inl e
    · exact Or.inr (by simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using out)
  have tipQ : ∀ w, D q w → w = k ∨ w = zQ :=
    nonBipartiteCoverNineTipUniqueOuter one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i k j y q p r zQ (by
        have h := seven
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h ⊢
        grind (instances := 5000)) ik ij iy kq jp yr restrictQ' restrictP' restrictR'' len9 hzQ' dqz
  have tipR : ∀ w, D r w → w = y ∨ w = zR :=
    nonBipartiteCoverNineTipUniqueOuter one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i y k j r q p zR (by
        have h := seven
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h ⊢
        grind (instances := 5000)) iy ik ij yr kq jp restrictR' restrictQ'' restrictP'' len9 hzR' drz
  refine ⟨p,q,r,zP,zQ,zR,seven,hzP,hzQ,hzR,len9,jp,kq,yr,dpz,dqz,drz,?_,?_,?_⟩
  · intro w
    constructor
    · intro h
      rcases tipP w h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact rev _ _ jp
      · exact dpz
  · intro w
    constructor
    · intro h
      rcases tipQ w h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact rev _ _ kq
      · exact dqz
  · intro w
    constructor
    · intro h
      rcases tipR w h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact rev _ _ yr
      · exact drz

theorem nonBipartiteCoverNineOuterNeighborDistinct {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r zP zQ zR,
        [i,j,k,y,p,q,r].Nodup ∧
        zP ∉ [i,j,k,y,p,q,r] ∧ zQ ∉ [i,j,k,y,p,q,r] ∧
        zR ∉ [i,j,k,y,p,q,r] ∧
        cover.length = 9 ∧ D j p ∧ D k q ∧ D y r ∧
        D p zP ∧ D q zQ ∧ D r zR ∧
        (∀ w, D p w ↔ w = j ∨ w = zP) ∧
        (∀ w, D q w ↔ w = k ∨ w = zQ) ∧
        (∀ w, D r w ↔ w = y ∨ w = zR) ∧
        ¬ (zP = zQ ∧ zP = zR) := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,zP,zQ,zR,seven,hzP,hzQ,hzR,len9,jp,kq,yr,dpz,dqz,drz,exactP,exactQ,exactR⟩ :=
    nonBipartiteCoverNineOuterExactNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  obtain ⟨pN,qN,rN,sevenN,jpN,kqN,yrN,degjN,degkN,degyN,_⟩ :=
    nonBipartiteCoverNineNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have p_ne_i : p ≠ i := by
    intro e
    apply (List.nodup_cons.mp seven).1
    simp [e]
  have q_ne_i : q ≠ i := by
    intro e
    apply (List.nodup_cons.mp seven).1
    simp [e]
  have r_ne_i : r ≠ i := by
    intro e
    apply (List.nodup_cons.mp seven).1
    simp [e]
  have pN_eq : pN = p := by
    rcases degjN p jp with e | e
    · exact False.elim (p_ne_i e)
    · exact e.symm
  have qN_eq : qN = q := by
    rcases degkN q kq with e | e
    · exact False.elim (q_ne_i e)
    · exact e.symm
  have rN_eq : rN = r := by
    rcases degyN r yr with e | e
    · exact False.elim (r_ne_i e)
    · exact e.symm
  have degj : ∀ w, D j w → w = i ∨ w = p := by
    intro w h
    rcases degjN w h with e | e
    · exact Or.inl e
    · exact Or.inr (e.trans pN_eq)
  have degk : ∀ w, D k w → w = i ∨ w = q := by
    intro w h
    rcases degkN w h with e | e
    · exact Or.inl e
    · exact Or.inr (e.trans qN_eq)
  have degy : ∀ w, D y w → w = i ∨ w = r := by
    intro w h
    rcases degyN w h with e | e
    · exact Or.inl e
    · exact Or.inr (e.trans rN_eq)
  refine ⟨p,q,r,zP,zQ,zR,seven,hzP,hzQ,hzR,len9,jp,kq,yr,dpz,dqz,drz,exactP,exactQ,exactR,?_⟩
  intro hall
  have zQz : zQ = zP := hall.1.symm
  have zRz : zR = zP := hall.2.symm
  have exactQz : ∀ w, D q w ↔ w = k ∨ w = zP := by
    simpa [zQz] using exactQ
  have exactRz : ∀ w, D r w ↔ w = y ∨ w = zP := by
    simpa [zRz] using exactR
  let E := [i,j,k,y,p,q,r,zP]
  have End : E.Nodup := by
    have h := seven
    simp only [E, List.nodup_cons, List.mem_cons, List.not_mem_nil] at h hzP ⊢
    grind
  have two := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing
  have allE : ∀ u, u ∈ E := by
    intro u
    apply Classical.byContradiction
    intro hu
    obtain ⟨v,w,uv,uw,vw⟩ := two u
    have inE : ∀ x, D u x → x ∈ E := by
      intro x ux
      apply Classical.byContradiction
      intro hx
      have xneu : x ≠ u := fun e => loopless u (e ▸ ux)
      let L10 := x :: u :: E
      have Lnd : L10.Nodup := by
        have hE := End
        simp only [L10, List.nodup_cons, List.mem_cons] at hx hu xneu hE ⊢
        grind
      have bound := Lnd.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
      simp [L10, E] at bound
      omega
    have vE : v ∈ E := inE v uv
    have wE : w ∈ E := inE w uw
    have onlyZ : ∀ x, x ∈ E → D u x → x = zP := by
      intro x hx hux
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
      · subst x
        exfalso
        have iu : D i u := rev _ _ hux
        have list4 : [j,k,y,u].Nodup := by
          have hE := End
          simp only [E, List.nodup_cons, List.mem_cons, List.not_mem_nil] at hu hE ⊢
          grind
        have adj4 : ∀ w ∈ [j,k,y,u], D i w := by
          intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact ij
          · exact ik
          · exact iy
          · exact iu
        have big := nonBipartiteFourNeighbors one sym loopless rev a f hom onto missing tri noFive bad
          cover all i [j,k,y,u] list4 adj4 (by simp)
        simp at big
        omega
      · subst x
        have hju : D j u := rev _ _ hux
        rcases degj u hju with e | e
        · exact False.elim (hu (by simp [E,e]))
        · exact False.elim (hu (by simp [E,e]))
      · subst x
        have hku : D k u := rev _ _ hux
        rcases degk u hku with e | e
        · exact False.elim (hu (by simp [E,e]))
        · exact False.elim (hu (by simp [E,e]))
      · subst x
        have hyu : D y u := rev _ _ hux
        rcases degy u hyu with e | e
        · exact False.elim (hu (by simp [E,e]))
        · exact False.elim (hu (by simp [E,e]))
      · subst x
        rcases (exactP u).mp (rev _ _ hux) with e | e
        · exact False.elim (hu (by simp [E,e]))
        · exact False.elim (hu (by simp [E,e]))
      · subst x
        rcases (exactQz u).mp (rev _ _ hux) with e | e
        · exact False.elim (hu (by simp [E,e]))
        · exact False.elim (hu (by simp [E,e]))
      · subst x
        rcases (exactRz u).mp (rev _ _ hux) with e | e
        · exact False.elim (hu (by simp [E,e]))
        · exact False.elim (hu (by simp [E,e]))
      · subst x
        rfl
    have hvz : v = zP := onlyZ v vE uv
    have hwz : w = zP := onlyZ w wE uw
    exact vw (hvz.trans hwz.symm)
  have i_ne_j : i ≠ j := fun e => loopless j (e ▸ ij)
  have i_ne_k : i ≠ k := fun e => loopless k (e ▸ ik)
  have i_ne_y : i ≠ y := fun e => loopless y (e ▸ iy)
  have i_ne_z : i ≠ zP := fun e => hzP (by rw [← e]; simp)
  have q_ne_z : q ≠ zP := fun e => hzP (by rw [← e]; simp)
  have r_ne_z : r ≠ zP := fun e => hzP (by rw [← e]; simp)
  have q_ne_j : q ≠ j := by
    have h := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h
    grind
  have r_ne_j : r ≠ j := by
    have h := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h
    grind
  have r_ne_k : r ≠ k := by
    have h := seven
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h
    grind
  have nip : ¬ D i p := by
    intro h
    rcases (exactP i).mp (rev _ _ h) with e | e
    · exact i_ne_j e
    · exact i_ne_z e
  have niq : ¬ D i q := by
    intro h
    rcases (exactQz i).mp (rev _ _ h) with e | e
    · exact i_ne_k e
    · exact i_ne_z e
  have nir : ¬ D i r := by
    intro h
    rcases (exactRz i).mp (rev _ _ h) with e | e
    · exact i_ne_y e
    · exact i_ne_z e
  have npq : ¬ D p q := by
    intro h
    rcases (exactP q).mp h with e | e
    · exact q_ne_j e
    · exact q_ne_z e
  have npr : ¬ D p r := by
    intro h
    rcases (exactP r).mp h with e | e
    · exact r_ne_j e
    · exact r_ne_z e
  have nqr : ¬ D q r := by
    intro h
    rcases (exactQz r).mp h with e | e
    · exact r_ne_k e
    · exact r_ne_z e
  have noA : ∀ u v, (u = i ∨ u = p ∨ u = q ∨ u = r) →
      (v = i ∨ v = p ∨ v = q ∨ v = r) → ¬ D u v := by
    intro u v hu hv e
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact loopless _ e
      | exact nip e | exact (fun h => nip (rev _ _ h)) e
      | exact niq e | exact (fun h => niq (rev _ _ h)) e
      | exact nir e | exact (fun h => nir (rev _ _ h)) e
      | exact npq e | exact (fun h => npq (rev _ _ h)) e
      | exact npr e | exact (fun h => npr (rev _ _ h)) e
      | exact nqr e | exact (fun h => nqr (rev _ _ h)) e
  have njk : ¬ D j k := tri j i k (rev _ _ ij) ik
  have njy : ¬ D j y := tri j i y (rev _ _ ij) iy
  have nky : ¬ D k y := tri k i y (rev _ _ ik) iy
  have njz : ¬ D j zP := tri j p zP jp dpz
  have dqzp : D q zP := hall.1.symm ▸ dqz
  have nkz : ¬ D k zP := tri k q zP kq dqzp
  have drzp : D r zP := hall.2.symm ▸ drz
  have nyz : ¬ D y zP := tri y r zP yr drzp
  have noB : ∀ u v, (u = j ∨ u = k ∨ u = y ∨ u = zP) →
      (v = j ∨ v = k ∨ v = y ∨ v = zP) → ¬ D u v := by
    intro u v hu hv e
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact loopless _ e
      | exact njk e | exact (fun h => njk (rev _ _ h)) e
      | exact njy e | exact (fun h => njy (rev _ _ h)) e
      | exact nky e | exact (fun h => nky (rev _ _ h)) e
      | exact njz e | exact (fun h => njz (rev _ _ h)) e
      | exact nkz e | exact (fun h => nkz (rev _ _ h)) e
      | exact nyz e | exact (fun h => nyz (rev _ _ h)) e
  have casesOf (u : U) (hu : u ∈ E) :
      (u = i ∨ u = p ∨ u = q ∨ u = r) ∨
      (u = j ∨ u = k ∨ u = y ∨ u = zP) := by
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let A : U → Prop := fun u => u = i ∨ u = p ∨ u = q ∨ u = r
  let color : U → Bool := fun u => if A u then false else true
  have proper : ∀ x v, D x v → color x ≠ color v := by
    intro x v hxy
    have hx := casesOf x (allE x)
    have hv := casesOf v (allE v)
    by_cases xA : A x <;> by_cases vA : A v
    · exact False.elim (noA x v xA vA hxy)
    · simp [color, xA, vA]
    · simp [color, xA, vA]
    · have xB : x = j ∨ x = k ∨ x = y ∨ x = zP := hx.resolve_left xA
      have vB : v = j ∨ v = k ∨ v = y ∨ v = zP := hv.resolve_left vA
      exact False.elim (noB x v xB vB hxy)
  exact bad ⟨color, proper⟩

theorem nonBipartiteCoverNineSharedOuterStep {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y p q r zP zQ zR,
      [i,j,k,y,p,q,r].Nodup →
      D i j → D i k → D i y →
      D j p → D k q → D y r → D p zP → D q zQ → D r zR →
      zP ∉ [i,j,k,y,p,q,r] → zQ ∉ [i,j,k,y,p,q,r] →
      zR ∉ [i,j,k,y,p,q,r] →
      (∀ w, D p w ↔ w = j ∨ w = zP) →
      (∀ w, D q w ↔ w = k ∨ w = zQ) →
      (∀ w, D r w ↔ w = y ∨ w = zR) →
      zP = zQ → zP ≠ zR →
      D zP zR ∧
      (∀ w, D zP w ↔ w = p ∨ w = q ∨ w = zR) ∧
      (∀ w, D zR w ↔ w = r ∨ w = zP) := by
  classical
  intro missing tri noFive bad cover all small i j k y p q r zP zQ zR
    seven ij ik iy jp kq yr dpz dqz drz hzP hzQ hzR exactP exactQ exactR hzpzq hne
  have exactQz : ∀ w, D q w ↔ w = k ∨ w = zP := by
    simpa [hzpzq.symm] using exactQ
  have dqzP : D q zP := by
    simpa [hzpzq.symm] using dqz
  have two := imageMinimumDegreeTwo one sym loopless rev a f hom onto missing
  have z_i : ¬ D zP i := by
    intro h
    have iz : D i zP := rev _ _ h
    have nd4 : [j,k,y,zP].Nodup := by
      have h7 := seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h7 hzP ⊢
      grind
    have adj4 : ∀ w ∈ [j,k,y,zP], D i w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ij
      · exact ik
      · exact iy
      · exact iz
    have big := nonBipartiteFourNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all i [j,k,y,zP] nd4 adj4 (by simp)
    simp at big
    omega
  have njz : ¬ D j zP := tri j p zP jp dpz
  have z_j : ¬ D zP j := fun h => njz (rev _ _ h)
  have nkz : ¬ D k zP := tri k q zP kq dqzP
  have z_k : ¬ D zP k := fun h => nkz (rev _ _ h)
  have n_yz : ¬ D y zP := by
    intro hyz
    have nd5 : [zP,p,j,i,y].Nodup := by
      have h7 := seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h7 hzP ⊢
      grind
    exact noFive zP p j i y nd5 (rev _ _ dpz) (rev _ _ jp) (rev _ _ ij) iy hyz
  have z_y : ¬ D zP y := fun h => n_yz (rev _ _ h)
  have w_i : ¬ D zR i := by
    intro h
    have iz : D i zR := rev _ _ h
    have nd4 : [j,k,y,zR].Nodup := by
      have h7 := seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h7 hzR ⊢
      grind
    have adj4 : ∀ w ∈ [j,k,y,zR], D i w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ij
      · exact ik
      · exact iy
      · exact iz
    have big := nonBipartiteFourNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all i [j,k,y,zR] nd4 adj4 (by simp)
    simp at big
    omega
  have w_y : ¬ D zR y := by
    have h := tri y r zR yr drz
    exact fun e => h (rev _ _ e)
  have w_k : ¬ D zR k := by
    intro h
    have nd5 : [k,i,y,r,zR].Nodup := by
      have h7 := seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h7 hzR ⊢
      grind
    exact noFive k i y r zR nd5 (rev _ _ ik) iy yr drz h
  have w_j : ¬ D zR j := by
    intro h
    have nd5 : [j,i,y,r,zR].Nodup := by
      have h7 := seven
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h7 hzR ⊢
      grind
    exact noFive j i y r zR nd5 (rev _ _ ij) iy yr drz h
  have w_p : ¬ D zR p := by
    intro h
    have hp : D p zR := rev _ _ h
    rcases (exactP zR).mp hp with e | e
    · exact hzR (by rw [← e]; simp)
    · exact hne.symm e
  have w_q : ¬ D zR q := by
    intro h
    have hq : D q zR := rev _ _ h
    rcases (exactQz zR).mp hq with e | e
    · exact hzR (by rw [← e]; simp)
    · exact hne.symm e
  have zr_not_list8 : zR ∉ [i,j,k,y,p,q,r,zP] := by
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e | e | e
    · exact hzR (by simp [e])
    · exact hzR (by simp [e])
    · exact hzR (by simp [e])
    · exact hzR (by simp [e])
    · exact hzR (by simp [e])
    · exact hzR (by simp [e])
    · exact hzR (by simp [e])
    · exact hne.symm e
  have w_neighbor : ∀ x, D zR x → x = r ∨ x = zP := by
    intro x hx
    by_cases hmem : x ∈ [i,j,k,y,p,q,r,zP]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · subst x; exact False.elim (w_i hx)
      · subst x; exact False.elim (w_j hx)
      · subst x; exact False.elim (w_k hx)
      · subst x; exact False.elim (w_y hx)
      · subst x; exact False.elim (w_p hx)
      · subst x; exact False.elim (w_q hx)
      · subst x; exact Or.inl rfl
      · subst x; exact Or.inr rfl
    · exfalso
      have xw : x ≠ zR := fun e => loopless zR (e ▸ hx)
      let L10 := x :: zR :: zP :: [i,j,k,y,p,q,r]
      have Lnd : L10.Nodup := by
        have h7 := seven
        simp only [L10, List.nodup_cons, List.mem_cons] at hmem hzP hzR hne xw h7 ⊢
        grind
      have bound := Lnd.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
      simp [L10] at bound
      omega
  have hxr : ∃ x, D zR x ∧ x ≠ r := by
    obtain ⟨a,b,wa,wb,ab⟩ := two zR
    by_cases har : a = r
    · refine ⟨b, wb, ?_⟩
      intro hbr
      exact ab (har.trans hbr.symm)
    · exact ⟨a, wa, har⟩
  obtain ⟨x,wx,xr⟩ := hxr
  have dzw : D zP zR := by
    rcases w_neighbor x wx with e | e
    · exact False.elim (xr e)
    · exact rev _ _ (e ▸ wx)
  have zrcore : ¬ D zP i ∧ ¬ D zP j ∧ ¬ D zP k ∧ ¬ D zP y :=
    ⟨z_i, z_j, z_k, z_y⟩
  have z_neighbor : ∀ x, D zP x → x = p ∨ x = q ∨ x = zR := by
    intro x hx
    by_cases hmem : x ∈ [i,j,k,y,p,q,r,zR]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · subst x; exact False.elim (z_i hx)
      · subst x; exact False.elim (z_j hx)
      · subst x; exact False.elim (z_k hx)
      · subst x; exact False.elim (z_y hx)
      · subst x; exact Or.inl rfl
      · subst x; exact Or.inr (Or.inl rfl)
      · subst x
        exfalso
        have rz : D r zP := rev _ _ hx
        rcases (exactR zP).mp rz with e | e
        · exact hzP (by rw [← e]; simp)
        · exact hne e
      · subst x; exact Or.inr (Or.inr rfl)
    · exfalso
      have xz : x ≠ zP := fun e => loopless zP (e ▸ hx)
      let L10 := x :: zP :: zR :: [i,j,k,y,p,q,r]
      have Lnd : L10.Nodup := by
        have h7 := seven
        simp only [L10, List.nodup_cons, List.mem_cons] at hmem hzP hzR hne xz h7 ⊢
        grind
      have bound := Lnd.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
      simp [L10] at bound
      omega
  refine ⟨dzw, ?_, ?_⟩
  · intro w
    constructor
    · exact z_neighbor w
    · rintro (rfl | rfl | rfl)
      · exact rev _ _ dpz
      · exact rev _ _ dqzP
      · exact dzw
  · intro w
    constructor
    · exact w_neighbor w
    · rintro (rfl | rfl)
      · exact rev _ _ drz
      · exact rev _ _ dzw

def ThetaAt {U : Type} (D : U → U → Prop) (i a b c p q r z w : U) : Prop :=
  [i,a,b,c,p,q,r].Nodup ∧
  z ∉ [i,a,b,c,p,q,r] ∧ w ∉ [i,a,b,c,p,q,r] ∧ z ≠ w ∧
  D i a ∧ D i b ∧ D i c ∧
  D a p ∧ D b q ∧ D c r ∧
  (∀ v, D a v ↔ v = i ∨ v = p) ∧
  (∀ v, D b v ↔ v = i ∨ v = q) ∧
  (∀ v, D c v ↔ v = i ∨ v = r) ∧
  D p z ∧ D q z ∧ D r w ∧ D z w ∧
  (∀ v, D p v ↔ v = a ∨ v = z) ∧
  (∀ v, D q v ↔ v = b ∨ v = z) ∧
  (∀ v, D r v ↔ v = c ∨ v = w) ∧
  (∀ v, D z v ↔ v = p ∨ v = q ∨ v = w) ∧
  (∀ v, D w v ↔ v = r ∨ v = z)

theorem nonBipartiteCoverNineTheta {T U : Type} {E : T → T → Prop} {D : U → U → Prop}
    (one : singleDifference E) (sym : ∀ x y, E x y → E y x)
    (loopless : ∀ u, ¬ D u u) (rev : ∀ u v, D u v → D v u)
    (a : T) (f : T → U) (hom : ∀ z w, E z w → D (f z) (f w))
    (onto : ∀ u, ∃ z, Reach E a z ∧ f z = u) :
    (∀ u, ∃ v, u ≠ v ∧ ¬ D u v) →
    (∀ i j k, D i j → D j k → ¬ D i k) →
    (∀ u v w x y, [u,v,w,x,y].Nodup → D u v → D v w → D w x → D x y → ¬ D y u) →
    (¬ ∃ color : U → Bool, ∀ i j, D i j → color i ≠ color j) →
    ∀ cover : List U, (∀ y, y ∈ cover) → cover.length ≤ 9 →
    ∀ i j k y, [i,j,k,y].Nodup → D i j → D i k → D i y →
      ∃ p q r z w,
        ThetaAt D i j k y p q r z w ∨
        ThetaAt D i j y k p r q z w ∨
        ThetaAt D i k y j q r p z w := by
  classical
  intro missing tri noFive bad cover all small i j k y nd ij ik iy
  obtain ⟨p,q,r,zP,zQ,zR,seven,hzP,hzQ,hzR,len9,jp,kq,yr,dpz,dqz,drz,
    exactP,exactQ,exactR,hnotall⟩ :=
    nonBipartiteCoverNineOuterNeighborDistinct one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  obtain ⟨pN,qN,rN,sevenN,jpN,kqN,yrN,degjN,degkN,degyN,_⟩ :=
    nonBipartiteCoverNineNeighbors one sym loopless rev a f hom onto missing tri noFive bad
      cover all small i j k y nd ij ik iy
  have p_ne_i : p ≠ i := by
    intro e
    apply (List.nodup_cons.mp seven).1
    simp [e]
  have q_ne_i : q ≠ i := by
    intro e
    apply (List.nodup_cons.mp seven).1
    simp [e]
  have r_ne_i : r ≠ i := by
    intro e
    apply (List.nodup_cons.mp seven).1
    simp [e]
  have pN_eq : pN = p := by
    rcases degjN p jp with e | e
    · exact False.elim (p_ne_i e)
    · exact e.symm
  have qN_eq : qN = q := by
    rcases degkN q kq with e | e
    · exact False.elim (q_ne_i e)
    · exact e.symm
  have rN_eq : rN = r := by
    rcases degyN r yr with e | e
    · exact False.elim (r_ne_i e)
    · exact e.symm
  have degj : ∀ v, D j v ↔ v = i ∨ v = p := by
    intro v
    constructor
    · intro h
      rcases degjN v h with e | e
      · exact Or.inl e
      · exact Or.inr (e.trans pN_eq)
    · rintro (rfl | rfl)
      · exact rev _ _ ij
      · exact jp
  have degk : ∀ v, D k v ↔ v = i ∨ v = q := by
    intro v
    constructor
    · intro h
      rcases degkN v h with e | e
      · exact Or.inl e
      · exact Or.inr (e.trans qN_eq)
    · rintro (rfl | rfl)
      · exact rev _ _ ik
      · exact kq
  have degy : ∀ v, D y v ↔ v = i ∨ v = r := by
    intro v
    constructor
    · intro h
      rcases degyN v h with e | e
      · exact Or.inl e
      · exact Or.inr (e.trans rN_eq)
    · rintro (rfl | rfl)
      · exact rev _ _ iy
      · exact yr
  by_cases hpq : zP = zQ
  · have hne : zP ≠ zR := fun e => hnotall ⟨hpq,e⟩
    have exactQz : ∀ v, D q v ↔ v = k ∨ v = zP := by
      simpa [hpq.symm] using exactQ
    have dqzP : D q zP := by
      simpa [hpq.symm] using dqz
    obtain ⟨dzw,exactZ,exactW⟩ :=
      nonBipartiteCoverNineSharedOuterStep one sym loopless rev a f hom onto missing tri noFive bad
        cover all small i j k y p q r zP zQ zR seven ij ik iy jp kq yr dpz dqz drz
        hzP hzQ hzR exactP exactQ exactR hpq hne
    refine ⟨p,q,r,zP,zR,Or.inl ?_⟩
    unfold ThetaAt
    exact ⟨seven,hzP,hzR,hne,ij,ik,iy,jp,kq,yr,degj,degk,degy,
      dpz,dqzP,drz,dzw,exactP,exactQz,exactR,exactZ,exactW⟩
  · by_cases hpr : zP = zR
    · have seven2 : [i,j,y,k,p,r,q].Nodup := by
        have h := seven
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h ⊢
        grind
      have hzP2 : zP ∉ [i,j,y,k,p,r,q] := by
        simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzP
      have hzR2 : zR ∉ [i,j,y,k,p,r,q] := by
        simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzR
      have hzQ2 : zQ ∉ [i,j,y,k,p,r,q] := by
        simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzQ
      obtain ⟨dzw,exactZ,exactW⟩ :=
        nonBipartiteCoverNineSharedOuterStep one sym loopless rev a f hom onto missing tri noFive bad
          cover all small i j y k p r q zP zR zQ seven2 ij iy ik jp yr kq dpz drz dqz
          hzP2 hzR2 hzQ2 exactP exactR exactQ hpr hpq
      have drzP : D r zP := by
        simpa [hpr] using drz
      have exactRzP : ∀ v, D r v ↔ v = y ∨ v = zP := by
        simpa [hpr] using exactR
      refine ⟨p,q,r,zP,zQ,Or.inr (Or.inl ?_)⟩
      unfold ThetaAt
      exact ⟨seven2,hzP2,hzQ2,hpq,ij,iy,ik,jp,yr,kq,degj,degy,degk,
        dpz,drzP,dqz,dzw,exactP,exactRzP,exactQ,exactZ,exactW⟩
    · by_cases hqr : zQ = zR
      · have hne : zQ ≠ zP := fun e => hpq e.symm
        have seven3 : [i,k,y,j,q,r,p].Nodup := by
          have h := seven
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h ⊢
          grind
        have hzQ3 : zQ ∉ [i,k,y,j,q,r,p] := by
          simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzQ
        have hzR3 : zR ∉ [i,k,y,j,q,r,p] := by
          simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzR
        have hzP3 : zP ∉ [i,k,y,j,q,r,p] := by
          simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using hzP
        obtain ⟨dzw,exactZ,exactW⟩ :=
          nonBipartiteCoverNineSharedOuterStep one sym loopless rev a f hom onto missing tri noFive bad
            cover all small i k y j q r p zQ zR zP seven3 ik iy ij kq yr jp dqz drz dpz
            hzQ3 hzR3 hzP3 exactQ exactR exactP hqr hne
        have drzQ : D r zQ := by
          simpa [hqr] using drz
        have exactRzQ : ∀ v, D r v ↔ v = y ∨ v = zQ := by
          simpa [hqr] using exactR
        refine ⟨p,q,r,zQ,zP,Or.inr (Or.inr ?_)⟩
        unfold ThetaAt
        exact ⟨seven3,hzQ3,hzP3,hne,ik,iy,ij,kq,yr,jp,degk,degy,degj,
          dqz,drzQ,dpz,dzw,exactQ,exactRzQ,exactP,exactZ,exactW⟩
      · exfalso
        let L10 := zP :: zQ :: zR :: [i,j,k,y,p,q,r]
        have Lnd : L10.Nodup := by
          have h7 := seven
          simp only [L10, List.nodup_cons, List.mem_cons] at h7 hzP hzQ hzR hpq hpr hqr ⊢
          grind
        have bound := Lnd.length_le_of_subset (l₂ := cover) (fun {_} _ => all _)
        simp [L10] at bound
        omega

end Inward23

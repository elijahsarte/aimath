import Init

namespace Hadamard.Forest

variable {α : Type}

/-- A column statistic and the total forced by the row Gram matrix. -/
structure Moment (α : Type) where
  value : α → Int
  target : Int

def Valid (cs : List α) (m : Moment α) : Prop :=
  (cs.map m.value).sum = m.target

def combine (terms : List (Int × Moment α)) : Moment α :=
  ⟨fun c => (terms.map fun t => t.1 * t.2.value c).sum,
   (terms.map fun t => t.1 * t.2.target).sum⟩

theorem splitSum (cs : List α) (k : Int) (f g : α → Int) :
    (cs.map (fun c => k * f c + g c)).sum =
      k * (cs.map f).sum + (cs.map g).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
    omega

theorem combine_valid (cs : List α) (terms : List (Int × Moment α))
    (h : ∀ t ∈ terms, Valid cs t.2) : Valid cs (combine terms) := by
  induction terms with
  | nil =>
    clear h
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change (0 : Int) + (cs.map (combine []).value).sum = 0
      exact (Int.zero_add _).trans ih
  | cons t ts ih =>
    have head := h t (by simp)
    have tail := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    unfold Valid at head tail ⊢
    change (cs.map (fun c => t.1 * t.2.value c + (combine ts).value c)).sum =
      t.1 * t.2.target + (combine ts).target
    rw [splitSum, head, tail]

/-- A modular row reduction witness rules out every multiplicity assignment. -/
theorem obstruction (cs : List α) (terms : List (Int × Moment α))
    (h : ∀ t ∈ terms, Valid cs t.2)
    (zero : ∀ c ∈ cs, (combine terms).value c % 101 = 0)
    (nonzero : (combine terms).target % 101 ≠ 0) : False := by
  have total := combine_valid cs terms h
  unfold Valid at total
  apply nonzero
  rw [← total]
  clear h total nonzero
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head := zero c (by simp)
    have tail := ih fun d hd => zero d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.sum_cons]
    omega


variable {ι : Type}

def rowSum (s : ι → α → Int) (is : List ι) (c : α) : Int :=
  (is.map fun i => s i c).sum

def dot (cs : List α) (f g : α → Int) : Int :=
  (cs.map fun c => f c * g c).sum

theorem expand (cs : List α) (s : ι → α → Int) (is : List ι) (f : α → Int) :
    dot cs (rowSum s is) f = (is.map fun i => dot cs (s i) f).sum := by
  induction is with
  | nil => induction cs <;> simp_all [dot, rowSum]
  | cons i is ih =>
    change (cs.map fun c => (s i c + rowSum s is c) * f c).sum =
      dot cs (s i) f + (is.map fun j => dot cs (s j) f).sum
    rw [← ih]
    unfold dot
    simpa only [Int.add_mul, Int.one_mul] using
      splitSum cs 1 (fun c => s i c * f c) (fun c => rowSum s is c * f c)

/-- Mixed moments also cover overlapping groups and nonconstant Gram blocks. -/
theorem gram_valid (cs : List α) (s : ι → α → Int) (is js : List ι)
    (G : ι → ι → Int) (h : ∀ i j, dot cs (s i) (s j) = G i j) :
    Valid cs ⟨fun c => rowSum s is c * rowSum s js c,
      (is.map fun i => (js.map fun j => G i j).sum).sum⟩ := by
  have inner (i : ι) : dot cs (s i) (rowSum s js) =
      (js.map fun j => G i j).sum := by
    have swap : dot cs (s i) (rowSum s js) = dot cs (rowSum s js) (s i) := by
      simp only [dot, Int.mul_comm (s i _) (rowSum s js _)]
    rw [swap, expand]
    have rev (j : ι) : dot cs (s j) (s i) = G i j := by
      rw [← h i j]
      simp only [dot, Int.mul_comm (s i _) (s j _)]
    simp only [rev]
  change dot cs (rowSum s is) (rowSum s js) = _
  rw [expand]
  simp only [inner]

/-- Bounds on individual profiles constrain the forced total even with repeats. -/
theorem interval (cs : List α) (m : Moment α) (lo hi : Int)
    (valid : Valid cs m) (bounds : ∀ c ∈ cs, lo ≤ m.value c ∧ m.value c ≤ hi) :
    (cs.length : Int) * lo ≤ m.target ∧ m.target ≤ (cs.length : Int) * hi := by
  unfold Valid at valid
  rw [← valid]
  clear valid
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have head := bounds c (by simp)
    have tail := ih fun d hd => bounds d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

/-- Sum a constant rectangle of a quadratic form via its two block sums. -/
theorem rectangle (x : ι → Int) (u v : List ι) (a : Int) :
    (u.map fun i => (v.map fun j => a * x i * x j).sum).sum =
      a * (u.map x).sum * (v.map x).sum := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have inner : (v.map fun j => a * x i * x j).sum = a * x i * (v.map x).sum := by
      clear ih
      induction v <;> simp_all [Int.mul_add]
    simp only [List.map_cons, List.sum_cons, inner, ih, Int.mul_add, Int.add_mul]

/-- Block expansion of the scaled adjugate correction. -/
def correction (us : List (List ι)) (q : List ι → List ι → Int) (x : ι → Int) : Int :=
  (us.map fun u => (us.map fun v =>
    (u.map fun i => (v.map fun j => q u v * x i * x j).sum).sum).sum).sum

theorem profile_equation (us : List (List ι)) (q : List ι → List ι → Int)
    (x : ι → Int) (d adjForm : Int)
    (decomp : 20 * adjForm = 23 * d + correction us q x)
    (column : adjForm = d) :
    3 * d + (us.map fun u => (us.map fun v =>
      q u v * (u.map x).sum * (v.map x).sum).sum).sum = 0 := by
  simp only [correction, rectangle] at decomp
  omega


/-- A projected support and the two totals forced by the Gram matrix. -/
structure Plane where
  a : Int
  b : Int
  target : Int × Int
  support : List (Int × Int)

def Plane.eval (p : Plane) (z : Int × Int) := p.a * z.1 + p.b * z.2

def Plane.check (p : Plane) : Bool :=
  p.support.all fun z => decide (p.eval p.target < 23 * p.eval z)

/-- A strict cut excludes even repeated columns, in any order. -/
theorem Plane.exclude (p : Plane) (cut : p.check = true)
    (cs : List α) (len : cs.length = 23) (x y : α → Int)
    (hx : (cs.map x).sum = p.target.1) (hy : (cs.map y).sum = p.target.2)
    (cover : ∀ c ∈ cs, (x c, y c) ∈ p.support) : False := by
  have scale (k : Int) (f : α → Int) :
      (cs.map fun c => k * f c).sum = k * (cs.map f).sum := by
    clear len hx hy cover
    induction cs <;> simp_all only [List.map_nil, List.sum_nil, Int.mul_zero,
      List.map_cons, List.sum_cons, Int.mul_add]
  let m : Moment α := ⟨fun c => 23 * p.eval (x c, y c), 23 * p.eval p.target⟩
  have valid : Valid cs m := by
    change (cs.map fun c => 23 * (p.a * x c + p.b * y c)).sum = _
    rw [scale, splitSum cs p.a x (fun c => p.b * y c), scale, hx, hy]
    rfl
  have lower (c : α) (hc : c ∈ cs) : p.eval p.target + 1 ≤ m.value c := by
    have h := of_decide_eq_true (List.all_eq_true.mp cut _ (cover c hc))
    change p.eval p.target < 23 * p.eval (x c, y c) at h
    change p.eval p.target + 1 ≤ 23 * p.eval (x c, y c)
    omega
  have total := valid
  unfold Valid at total
  have bound : (cs.length : Int) * (p.eval p.target + 1) ≤ (cs.map m.value).sum := by
    clear total valid len hx hy cover scale
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have h := lower c (by simp)
      have t := ih fun d hd => lower d (List.mem_cons_of_mem _ hd)
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
        Int.one_mul, List.map_cons, List.sum_cons]
      omega
  rw [total, len] at bound
  change (23 : Int) * (p.eval p.target + 1) ≤ 23 * p.eval p.target at bound
  omega

-- Generated by python -B tests/separation.py --lean
def planes : List Plane := [
  -- forest (((1, (2, 1)), (3, (2, 1)), (1, (4, 4))), (4,), 464208013916015625), moments 5 and 30
  ⟨-34, -26, (-2, -8), [(-2, -2), (-2, 0), (-2, 2), (0, -6), (0, -2), (2, -8), (2, -6), (2, -4)]⟩,
  -- forest (((1, (2, 2)), (3, (1, 1)), (1, (3, 3))), (2, 2, 1, 1), 467240602500000000), moments 3 and 28
  ⟨12, 70, (96, 44), [(0, 4), (4, 4), (16, 0), (16, 4)]⟩,
  -- forest (((3, (1, 1)), (3, (1, 1)), (1, (7, 1))), (1, 1, 1, 1), 462944160000000000), moments 1 and 6
  ⟨23, 23, (87, 87), [(1, 9), (9, 1), (9, 9)]⟩,
  -- forest (((3, (1, 1)), (4, (1, 1, 1))), (3, 3, 1, 1, 1, 1, 1), 462944160000000000), moments 3 and 15
  ⟨31, 13, (44, 95), [(0, 9), (0, 25), (4, 1), (4, 9), (4, 25)]⟩,
  -- forest (((1, (4, 1)), (3, (1, 1, 1)), (3, (4, 1))), (1, 1, 1), 447912293906250000), moments 2 and 7
  ⟨37, 14, (3, -3), [(-1, 3), (1, -1), (1, 1), (1, 3)]⟩,
  -- forest (((3, (1, 1, 1)), (5, (1, 1))), (4, 1, 1, 1, 1, 1, 1), 462944160000000000), moments 10 and 15
  ⟨66, 14, (44, 108), [(0, 16), (4, 4), (4, 36)]⟩,
  -- forest (((3, (2, 1)), (1, (5, 1))), (5, 4, 1), 474807128906250000), moments 1 and 6
  ⟨18, 38, (87, 52), [(1, 4), (9, 0), (9, 4)]⟩,
  -- forest (((1, (5, 1)), (1, (5, 1))), (5, 4), 472656250000000000), moments 2 and 11
  ⟨-17, 18, (3, -1), [(-1, -1), (-1, 1), (1, 1)]⟩,
  -- forest (((4, (2, 1)), (1, (4, 4))), (4, 3), 458794555664062500), moments 4 and 7
  ⟨-46, 92, (24, -4), [(-8, 4), (-4, -2), (-4, 2), (0, 0), (0, 4), (4, 2)]⟩,
  -- forest (((1, (5, 2, 1)), (1, (5, 4))), (3, 1), 440979003906250000), moments 5 and 9
  ⟨45, 14, (-2, -10), [(-2, 6), (0, 0), (2, -6), (2, 2)]⟩,
  -- path ((1, 1, 1, 3, 1), (6, 5, 1, 1, 1, 1, 1), 478691015625000000), moments 2 and 4
  ⟨-17, 18, (3, -1), [(-1, -1), (-1, 1), (1, 1)]⟩,
  -- path ((1, 1, 1, 4, 1), (4, 3, 3, 3, 2), 486506250000000000), moments 2 and 10
  ⟨152, 18, (3, 128), [(-1, 16), (1, 0), (1, 4), (1, 16)]⟩,
  -- path ((1, 1, 1, 4, 1, 2, 4, 1), (4, 4), 446808691406250000), moments 4 and 5
  ⟨18, -17, (-1, 3), [(-1, -1), (1, -1), (1, 1)]⟩,
  -- path ((1, 1, 2, 3, 1), (6, 5, 4), 469974517822265625), moments 5 and 10
  ⟨-19, 14, (6, 87), [(-2, 1), (-2, 9), (0, 9), (2, 9)]⟩,
  -- path ((1, 1, 3, 1, 1, 3, 1, 1, 3), (8,), 446704254150390625), moments 2 and 32
  ⟨-17, 18, (3, -1), [(-1, -1), (1, 1)]⟩,
  -- path ((1, 1, 3, 1, 3, 1, 1, 4), (4, 4), 465166625976562500), moments 2 and 15
  ⟨76, 18, (3, 87), [(-1, 9), (1, 1)]⟩,
  -- path ((1, 1, 4, 1, 3, 1, 1, 4), (4, 3), 457208404541015625), moments 5 and 18
  ⟨-17, 18, (12, -4), [(-4, -4), (-2, -2), (-2, 2), (0, 0), (2, 2), (4, 4)]⟩,
  -- path ((1, 1, 5, 2, 1), (5, 5, 2, 1), 451416015625000000), moments 26 and 30
  ⟨-16, 17, (-2, -10), [(-2, -2), (-2, 0), (-2, 2), (0, 0), (0, 4), (0, 10), (2, 2)]⟩,
  -- path ((1, 3, 1, 1, 3, 1, 1, 4), (4, 4), 472871118164062500), moments 14 and 26
  ⟨-23, -23, (9, -3), [(-3, -3), (-3, 3), (-1, -1), (-1, 1), (1, -1), (3, -3)]⟩,
  -- path ((1, 3, 1, 6, 1), (4, 4, 2, 1), 455625000000000000), moments 3 and 11
  ⟨12, -37, (87, -1), [(1, -1), (9, -1), (9, 1)]⟩,
  -- path ((1, 4, 1, 6), (3, 3, 1, 1, 1, 1, 1), 455625000000000000), moments 3 and 17
  ⟨-29, 14, (128, -24), [(0, 0), (4, -4), (4, 0), (4, 4), (4, 12), (16, 24)]⟩,
  -- path ((2, 1, 1, 3, 1, 1, 1, 5), (4, 4), 473516015625000000), moments 2 and 29
  ⟨23, 23, (6, -10), [(-2, 2), (-2, 6), (0, 0), (2, -2), (2, 2)]⟩,
  -- path ((2, 1, 2, 1, 2, 2, 1, 6), (6,), 440979003906250000), moments 1 and 43
  ⟨-23, 23, (52, -6), [(0, -2), (0, 0), (0, 4), (4, 2), (4, 4), (4, 6)]⟩,
  -- path ((2, 1, 4, 1, 2), (7, 1, 1, 1, 1, 1, 1), 455625000000000000), moments 2 and 7
  ⟨-17, 18, (6, -2), [(-2, -2), (-2, 2), (0, 0), (2, 2)]⟩,
  -- path ((2, 2, 1, 2, 1, 1, 1, 1, 3), (9,), 445556250000000000), moments 2 and 51
  ⟨30, 17, (12, -9), [(-4, 9), (0, 3), (0, 5), (0, 7), (0, 9), (4, -3), (4, 3), (4, 5)]⟩,
  -- path ((2, 4, 1, 1, 2, 3), (6, 3, 1), 457102758789062500), moments 2 and 8
  ⟨-24, 63, (24, -4), [(-4, -2), (-4, 2), (0, 0), (0, 4), (8, 4)]⟩,
  -- path ((2, 4, 1, 5), (5, 4, 2), 454044342041015625), moments 3 and 5
  ⟨-4, 35, (128, 12), [(0, 0), (4, 2), (16, 4)]⟩,
  -- path ((4, 1, 1, 1, 3, 5), (5, 2, 1), 448272094726562500), moments 1 and 39
  ⟨8, -62, (128, -5), [(0, -5), (0, -3), (4, -5), (4, -3), (16, -5), (16, -3), (16, 1)]⟩,
  -- path ((5, 1, 1, 1, 2, 2, 1, 5), (5,), 448795318603515625), moments 8 and 29
  ⟨-39, -15, (-1, -25), [(-1, -15), (-1, -5), (-1, -3), (-1, -1), (-1, 1), (1, -15), (1, -9), (1, -5)]⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem planes_checked : planes.length = 29 ∧ planes.all Plane.check = true := by
  decide +kernel

theorem exclude_plane (p : Plane) (hp : p ∈ planes)
    (cs : List α) (len : cs.length = 23) (x y : α → Int)
    (hx : (cs.map x).sum = p.target.1) (hy : (cs.map y).sum = p.target.2)
    (cover : ∀ c ∈ cs, (x c, y c) ∈ p.support) : False :=
  p.exclude (List.all_eq_true.mp planes_checked.2 p hp) cs len x y hx hy cover

structure Cut where
  weights : List Int
  target : List Int
  support : List (List Int)

def weighted : List Int → List Int → Int
  | a :: w, x :: xs => a * x + weighted w xs
  | _, _ => 0

/-- Sum one coordinate at a time, retaining the same column indexing. -/
def Totals (cs : List α) (f : α → List Int) : List Int → Prop
  | [] => ∀ c ∈ cs, f c = []
  | t :: ts => (∀ c ∈ cs, f c ≠ []) ∧
    (cs.map fun c => (f c).headD 0).sum = t ∧
    Totals cs (fun c => (f c).tail) ts

theorem weighted_total (cs : List α) (f : α → List Int) (w t : List Int)
    (h : Totals cs f t) (size : w.length = t.length) :
    (cs.map fun c => weighted w (f c)).sum = weighted w t := by
  induction w generalizing f t with
  | nil =>
    clear h size
    induction cs <;> simp_all [weighted]
  | cons a w ih =>
    cases t with
    | nil => simp at size
    | cons b t =>
      rw [Totals] at h
      have eq := List.map_congr_left (l := cs)
        (f := fun c => weighted (a :: w) (f c))
        (g := fun c => a * (f c).headD 0 + weighted w (f c).tail) (by
          intro c hc
          have ne := h.1 c hc
          cases he : f c with
          | nil => exact False.elim (ne he)
          | cons => rfl)
      rw [eq, splitSum cs a (fun c => (f c).headD 0)
        (fun c => weighted w (f c).tail), h.2.1, ih _ _ h.2.2 (by simpa using size)]
      rfl

def Cut.check (p : Cut) : Bool :=
  p.weights.length == p.target.length &&
    p.support.all fun z => decide (weighted p.weights p.target < 23 * weighted p.weights z)

theorem Cut.exclude (p : Cut) (cut : p.check = true)
    (cs : List α) (len : cs.length = 23) (f : α → List Int)
    (h : Totals cs f p.target) (cover : ∀ c ∈ cs, f c ∈ p.support) : False := by
  obtain ⟨size, strict⟩ := Bool.and_eq_true_iff.mp cut
  have total := weighted_total cs f p.weights p.target h (eq_of_beq size)
  let q : Plane := ⟨1, 0, (weighted p.weights p.target, 0),
    p.support.map fun z => (weighted p.weights z, 0)⟩
  have checked : q.check = true := by
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    simpa [Plane.eval, q] using List.all_eq_true.mp strict v hv
  apply q.exclude checked cs len (fun c => weighted p.weights (f c)) (fun _ => 0) total
  · change (cs.map fun _ => (0 : Int)).sum = 0
    clear total len h cover
    induction cs <;> simp_all
  · intro c hc
    exact List.mem_map.mpr ⟨f c, cover c hc, rfl⟩

def residual : List Cut := [
  -- forest (((2, (1, 1, 1)), (3, (1, 1, 1)), (3, (1, 1, 1)), (3, (1, 1, 1))), (), 440086292100000000), moments (1, 2, 3)
  ⟨[-132, -286, 298],
   [52, 18, 63],
   [[0, 0, 1],
     [0, 0, 9],
     [4, -2, 1],
     [4, 6, 9]]⟩,
  -- forest (((3, (1, 1)), (3, (1, 1)), (3, (1, 1))), (2, 2, 2, 2), 482434430625000000), moments (2, 9, 20)
  ⟨[-1674, -1674, -1643],
   [18, 18, 18],
   [[-6, -6, 6],
     [-6, 2, 6],
     [-6, 6, -6],
     [-6, 6, 2],
     [0, 0, 0],
     [2, -6, 6],
     [2, 6, -6],
     [6, -6, -6],
     [6, -6, 2],
     [6, 2, -6]]⟩,
  -- forest (((1, (4, 1)), (1, (2, 2, 2, 2))), (5, 3), 443680883789062500), moments (2, 15, 16)
  ⟨[-4485, -1242, -2484],
   [3, 160, -3],
   [[-1, 0, -3],
     [-1, 0, 1],
     [-1, 4, 3],
     [-1, 16, -3],
     [1, 0, -1],
     [1, 0, 1],
     [1, 4, -3],
     [1, 4, -1]]⟩,
  -- forest (((2, (2, 1, 1)), (2, (4, 1)), (1, (5, 1, 1))), (2,), 444305566406250000), moments (5, 8, 17)
  ⟨[-1127, 552, 575],
   [-4, -4, -8],
   [[-4, -4, -4],
     [-4, -4, 4],
     [-4, 0, -8],
     [-4, 0, 4],
     [-4, 0, 8],
     [-4, 4, -4],
     [0, 0, 0],
     [0, 4, -4],
     [4, 4, 4]]⟩,
  -- forest (((1, (5, 1)), (2, (5, 1))), (4, 4), 461975097656250000), moments (2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24)
  ⟨[3270, -1620, -3050, -1731, -11450, -6040, -3430, 4205, -4700, -15390, -4080, 2610, 950, 2250, -650, 1450, 2204, 380, 1480, 1480],
   [3, 15, -5, 175, -2, -2, -10, 52, -1, -1, -5, 6, -5, -5, -25, -5, 175, -8, -8, -40],
   [[-1, -5, 5, 25, -2, 2, 10, 4, 1, -1, -5, -2, -5, 5, 25, -5, 25, -2, 2, 10],
     [-1, -5, 5, 25, -2, 2, 10, 4, 1, -1, -5, -2, 5, -5, -25, 5, 25, 2, -2, -10],
     [-1, -3, 3, 9, 2, -2, -6, 4, 1, -1, -3, 2, -1, 1, 3, -1, 1, 2, -2, -6],
     [-1, -1, 1, 1, -2, 2, 2, 4, -1, 1, 1, 2, -3, 3, 3, 3, 9, 4, -4, -4],
     [-1, -1, 1, 1, 0, 0, 0, 0, 1, -1, -1, 0, -3, 3, 3, -3, 9, 2, -2, -2],
     [-1, -1, 1, 1, 2, -2, -2, 4, -1, 1, 1, -2, 3, -3, -3, -3, 9, -8, 8, 8],
     [-1, 1, -1, 1, 0, 0, 0, 0, -1, 1, -1, 0, -3, 3, -3, 3, 9, 2, -2, 2],
     [-1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 1, 0, 3, -3, 3, 3, 9, -2, 2, -2],
     [-1, 3, -3, 9, -2, 2, -6, 4, -1, 1, -3, 2, -1, 1, -3, 1, 1, -8, 8, -24],
     [-1, 3, -3, 9, -2, 2, -6, 4, 1, -1, 3, -2, 1, -1, 3, 1, 1, -2, 2, -6],
     [-1, 3, -3, 9, 0, 0, 0, 0, -1, 1, -3, 0, -1, 1, -3, 1, 1, 8, -8, 24],
     [-1, 5, -5, 25, 0, 0, 0, 0, -1, 1, -5, 0, 5, -5, 25, -5, 25, 4, -4, 20],
     [1, -5, -5, 25, 2, 2, -10, 4, 1, 1, -5, 2, -5, -5, 25, -5, 25, 0, 0, 0],
     [1, -3, -3, 9, -2, -2, 6, 4, 1, 1, -3, -2, -1, -1, 3, -1, 1, -2, -2, 6],
     [1, -3, -3, 9, 0, 0, 0, 0, -1, -1, 3, 0, 1, 1, -3, -1, 1, -2, -2, 6],
     [1, -3, -3, 9, 2, 2, -6, 4, 1, 1, -3, 2, 1, 1, -3, 1, 1, -4, -4, 12],
     [1, -1, -1, 1, 2, 2, -2, 4, 1, 1, -1, 2, 3, 3, -3, 3, 9, 2, 2, -2],
     [1, 1, 1, 1, -2, -2, -2, 4, 1, 1, 1, -2, -3, -3, -3, -3, 9, -4, -4, -4],
     [1, 1, 1, 1, 2, 2, 2, 4, -1, -1, -1, -2, 3, 3, 3, -3, 9, 2, 2, 2],
     [1, 3, 3, 9, -2, -2, -6, 4, 1, 1, 3, -2, -1, -1, -3, -1, 1, 2, 2, 6],
     [1, 3, 3, 9, 0, 0, 0, 0, -1, -1, -3, 0, 1, 1, 3, -1, 1, 2, 2, 6],
     [1, 5, 5, 25, -2, -2, -10, 4, 1, 1, 5, -2, 5, 5, 25, 5, 25, -2, -2, -10]]⟩,
  -- path_blocks ((1, 3, 2, 1, 5), (6, 5), 448795318603515625), moments (2, 7, 22)
  ⟨[948, 2923, -725],
   [9, -1, -6],
   [[-3, 1, -4],
     [-1, -1, -6],
     [-1, 1, -2],
     [-1, 1, 2],
     [1, -1, -4],
     [1, 1, 0],
     [1, 1, 4],
     [3, -1, -2],
     [3, 1, 6]]⟩,
  -- path_blocks ((1, 4, 1, 3, 2), (5, 5, 1, 1), 461975097656250000), moments (2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20)
  ⟨[20, 2, -86, -48, -6, 24, -90, 523, -138, 50, -297, 4, -279, 24, -636, 273, -297],
   [12, 128, -1, 12, -3, -12, 9, -2, -8, -2, 18, 52, -2, -8, -2, -6, -4],
   [[-4, 16, -1, 4, -1, 4, 1, 0, 0, 0, 0, 0, 2, -8, -2, -2, 0],
     [-4, 16, -1, 4, 1, -4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [-4, 16, 1, -4, -3, 12, -3, 2, -8, 2, -6, 4, 2, -8, 2, -6, 4],
     [-4, 16, 1, -4, 3, -12, 3, -2, 8, -2, -6, 4, 2, -8, 2, 6, -4],
     [-2, 4, 1, -2, 3, -6, 3, 0, 0, 0, 0, 0, -2, 4, -2, -6, 0],
     [0, 0, -1, 0, -3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, -1, 0, -1, 0, 1, -2, 0, 2, 2, 4, 2, 0, -2, -2, -4],
     [2, 4, -1, -2, -3, -6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [2, 4, -1, -2, -1, -2, 1, 0, 0, 0, 0, 0, -2, -4, 2, 2, 0],
     [2, 4, 1, 2, -3, -6, -3, -2, -4, -2, 6, 4, -2, -4, -2, 6, 4],
     [2, 4, 1, 2, 1, 2, 1, -2, -4, -2, -2, 4, 0, 0, 0, 0, 0],
     [2, 4, 1, 2, 1, 2, 1, 2, 4, 2, 2, 4, 0, 0, 0, 0, 0],
     [2, 4, 1, 2, 3, 6, 3, -2, -4, -2, -6, 4, -2, -4, -2, -6, 4],
     [2, 4, 1, 2, 3, 6, 3, 2, 4, 2, 6, 4, -2, -4, -2, -6, -4],
     [4, 16, -1, -4, -1, -4, 1, 2, 8, -2, -2, 4, 2, 8, -2, -2, 4],
     [4, 16, -1, -4, 1, 4, -1, 2, 8, -2, 2, 4, 0, 0, 0, 0, 0],
     [4, 16, 1, 4, -1, -4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [4, 16, 1, 4, 3, 12, 3, 0, 0, 0, 0, 0, 2, 8, 2, 6, 0]]⟩,
  -- path_blocks ((5, 1, 2, 1, 1, 2, 1, 5), (5,), 448795318603515625), moments (1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36)
  ⟨[599, -6148, 977, -8981, 943, -877, -18001, -4013, 4018, 14975, 6106, 13983, 2875, 3036, 3014, 6106, -4013, 943, -321, 24149, 3036, 14975, -18001, -8981, 2130, -321, 2875, 4018, -877, 977, -6148, 599],
   [175, 15, -10, 6, 52, -5, -1, 6, -5, -1, -2, 3, -10, -2, -4, -2, 6, 52, -5, -1, -2, -1, -1, 6, -25, -5, -10, -5, -5, -10, 15, 175],
   [[1, -1, -2, 2, 4, -1, 1, 2, -1, 1, 2, 1, -2, 2, 4, 2, 2, 4, -1, 1, 2, 1, 1, 2, 3, -3, -6, -3, -3, -6, -3, 9],
     [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 1, 0, -1, 1, 0, 1, 1, 0, 1, 1],
     [1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 0, 1, 2, -2, 0, -2, -2, 4, -1, 1, 0, 1, 1, -2, -5, 5, 0, 5, 5, -10, 5, 25],
     [1, -1, 2, -2, 4, -1, 1, -2, 1, -1, 2, -1, 2, -2, 4, -2, 2, 4, -1, 1, -2, 1, -1, -2, -5, 5, -10, 5, -5, -10, 5, 25],
     [1, -1, 2, -2, 4, 1, -1, 2, 1, -1, 2, 1, -2, 2, -4, -2, -2, 4, -1, 1, -2, -1, -1, 2, -1, 1, -2, -1, -1, 2, 1, 1],
     [1, 1, -2, -2, 4, -1, -1, 2, -1, -1, 2, 1, -2, -2, 4, 2, 2, 4, -1, -1, 2, 1, 1, 2, -5, -5, 10, 5, 5, 10, 5, 25],
     [1, 1, -2, -2, 4, -1, -1, 2, -1, -1, 2, 1, 0, 0, 0, 0, 0, 0, -1, -1, 2, 1, 1, 0, -5, -5, 10, 5, 5, 0, 5, 25],
     [1, 1, -2, -2, 4, -1, -1, 2, -1, -1, 2, 1, 2, 2, -4, -2, -2, 4, -1, -1, 2, 1, 1, -2, -3, -3, 6, 3, 3, -6, 3, 9],
     [1, 1, -2, -2, 4, -1, -1, 2, 1, 1, -2, -1, -2, -2, 4, 2, -2, 4, -1, -1, 2, 1, -1, 2, 5, 5, -10, -5, 5, -10, -5, 25],
     [1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, -2, -2, 0, 2, -2, 4, -1, -1, 0, 1, -1, 2, -5, -5, 0, 5, -5, 10, 5, 25],
     [1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, 2, 2, 0, -2, 2, 4, -1, -1, 0, 1, -1, -2, -3, -3, 0, 3, -3, -6, 3, 9],
     [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1, 0, -1, -1, 0, -1, 1],
     [1, 1, 2, 2, 4, -1, -1, -2, -1, -1, -2, 1, -2, -2, -4, 2, 2, 4, 1, 1, 2, -1, -1, -2, -1, -1, -2, 1, 1, 2, -1, 1],
     [1, 1, 2, 2, 4, -1, -1, -2, -1, -1, -2, 1, 0, 0, 0, 0, 0, 0, 1, 1, 2, -1, -1, 0, 5, 5, 10, -5, -5, 0, 5, 25],
     [1, 1, 2, 2, 4, -1, -1, -2, -1, -1, -2, 1, 2, 2, 4, -2, -2, 4, 1, 1, 2, -1, -1, 2, 1, 1, 2, -1, -1, 2, 1, 1],
     [9, -3, -6, 2, 4, -3, 1, 2, -3, 1, 2, 1, -6, 2, 4, 2, 2, 4, -3, 1, 2, 1, 1, 2, 3, -1, -2, -1, -1, -2, -1, 1],
     [9, -3, -6, 2, 4, -3, 1, 2, -3, 1, 2, 1, 0, 0, 0, 0, 0, 0, -3, 1, 2, 1, 1, 0, -9, 3, 6, 3, 3, 0, 3, 9],
     [9, -3, -6, 2, 4, 3, -1, -2, -3, 1, 2, -1, -6, 2, 4, -2, 2, 4, 3, -1, -2, 1, -1, -2, 9, -3, -6, 3, -3, -6, 3, 9],
     [9, -3, -6, 2, 4, 3, -1, -2, -3, 1, 2, -1, 6, -2, -4, 2, -2, 4, -3, 1, 2, -1, 1, -2, -9, 3, 6, -3, 3, -6, 3, 9],
     [9, -3, 0, 0, 0, -3, 1, 0, -3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, -1, 0, -1, -1, 0, -15, 5, 0, 5, 5, 0, -5, 25],
     [9, -3, 0, 0, 0, -3, 1, 0, 3, -1, 0, -1, 0, 0, 0, 0, 0, 0, -3, 1, 0, 1, -1, 0, -9, 3, 0, 3, -3, 0, 3, 9],
     [9, -3, 0, 0, 0, 3, -1, 0, -3, 1, 0, -1, 6, -2, 0, 2, -2, 4, 3, -1, 0, 1, -1, 2, -15, 5, 0, -5, 5, -10, -5, 25],
     [9, -3, 6, -2, 4, 3, -1, 2, 3, -1, 2, 1, 6, -2, 4, 2, 2, 4, 3, -1, 2, 1, 1, 2, -15, 5, -10, -5, -5, -10, -5, 25],
     [9, 3, -6, -2, 4, -3, -1, 2, 3, 1, -2, -1, -6, -2, 4, 2, -2, 4, -3, -1, 2, 1, -1, 2, 9, 3, -6, -3, 3, -6, -3, 9],
     [9, 3, -6, -2, 4, -3, -1, 2, 3, 1, -2, -1, 0, 0, 0, 0, 0, 0, -3, -1, 2, 1, -1, 0, -3, -1, 2, 1, -1, 0, 1, 1],
     [9, 3, -6, -2, 4, 3, 1, -2, -3, -1, 2, -1, -6, -2, 4, -2, 2, 4, 3, 1, -2, 1, -1, -2, -15, -5, 10, -5, 5, 10, -5, 25],
     [9, 3, -6, -2, 4, 3, 1, -2, -3, -1, 2, -1, 0, 0, 0, 0, 0, 0, 3, 1, -2, 1, -1, 0, -15, -5, 10, -5, 5, 0, -5, 25],
     [9, 3, -6, -2, 4, 3, 1, -2, -3, -1, 2, -1, 6, 2, -4, 2, -2, 4, 3, 1, -2, 1, -1, 2, -9, -3, 6, -3, 3, -6, -3, 9],
     [9, 3, -6, -2, 4, 3, 1, -2, 3, 1, -2, 1, -6, -2, 4, -2, -2, 4, 3, 1, -2, 1, 1, -2, 15, 5, -10, 5, 5, -10, 5, 25],
     [9, 3, -6, -2, 4, 3, 1, -2, 3, 1, -2, 1, 6, 2, -4, 2, 2, 4, -3, -1, 2, -1, -1, -2, -3, -1, 2, -1, -1, -2, 1, 1],
     [9, 3, 0, 0, 0, -3, -1, 0, 3, 1, 0, -1, 0, 0, 0, 0, 0, 0, 3, 1, 0, -1, 1, 0, -9, -3, 0, 3, -3, 0, -3, 9],
     [9, 3, 0, 0, 0, 3, 1, 0, 3, 1, 0, 1, -6, -2, 0, -2, -2, 4, 3, 1, 0, 1, 1, -2, -15, -5, 0, -5, -5, 10, -5, 25],
     [9, 3, 0, 0, 0, 3, 1, 0, 3, 1, 0, 1, 6, 2, 0, 2, 2, 4, 3, 1, 0, 1, 1, 2, -9, -3, 0, -3, -3, -6, -3, 9],
     [25, -5, -10, 2, 4, -5, 1, 2, -5, 1, 2, 1, -10, 2, 4, 2, 2, 4, 5, -1, -2, -1, -1, -2, -15, 3, 6, 3, 3, 6, -3, 9],
     [25, -5, -10, 2, 4, 5, -1, -2, -5, 1, 2, -1, -10, 2, 4, -2, 2, 4, 5, -1, -2, 1, -1, -2, 5, -1, -2, 1, -1, -2, 1, 1],
     [25, -5, -10, 2, 4, 5, -1, -2, -5, 1, 2, -1, 0, 0, 0, 0, 0, 0, 5, -1, -2, 1, -1, 0, -15, 3, 6, -3, 3, 0, -3, 9],
     [25, -5, 0, 0, 0, 5, -1, 0, -5, 1, 0, -1, 10, -2, 0, 2, -2, 4, -5, 1, 0, -1, 1, -2, -15, 3, 0, -3, 3, -6, 3, 9],
     [25, -5, 0, 0, 0, 5, -1, 0, 5, -1, 0, 1, 0, 0, 0, 0, 0, 0, 5, -1, 0, 1, 1, 0, -15, 3, 0, -3, -3, 0, -3, 9],
     [25, -5, 10, -2, 4, -5, 1, -2, -5, 1, -2, 1, 0, 0, 0, 0, 0, 0, -5, 1, -2, 1, 1, 0, -15, 3, -6, 3, 3, 0, 3, 9],
     [25, -5, 10, -2, 4, 5, -1, 2, -5, 1, -2, -1, 10, -2, 4, 2, -2, 4, -5, 1, -2, -1, 1, -2, -15, 3, -6, -3, 3, -6, 3, 9],
     [25, 5, -10, -2, 4, -5, -1, 2, 5, 1, -2, -1, -10, -2, 4, 2, -2, 4, 5, 1, -2, -1, 1, -2, -5, -1, 2, 1, -1, 2, -1, 1],
     [25, 5, -10, -2, 4, 5, 1, -2, 5, 1, -2, 1, -10, -2, 4, -2, -2, 4, 5, 1, -2, 1, 1, -2, 15, 3, -6, 3, 3, -6, 3, 9],
     [25, 5, -10, -2, 4, 5, 1, -2, 5, 1, -2, 1, 0, 0, 0, 0, 0, 0, 5, 1, -2, 1, 1, 0, -5, -1, 2, -1, -1, 0, -1, 1],
     [25, 5, 0, 0, 0, -5, -1, 0, -5, -1, 0, 1, 10, 2, 0, -2, -2, 4, 5, 1, 0, -1, -1, 2, 5, 1, 0, -1, -1, 2, 1, 1],
     [25, 5, 0, 0, 0, 5, 1, 0, 5, 1, 0, 1, 10, 2, 0, 2, 2, 4, -5, -1, 0, -1, -1, -2, -5, -1, 0, -1, -1, -2, 1, 1],
     [25, 5, 10, 2, 4, -5, -1, -2, 5, 1, 2, -1, 0, 0, 0, 0, 0, 0, -5, -1, -2, 1, -1, 0, -5, -1, -2, 1, -1, 0, 1, 1],
     [25, 5, 10, 2, 4, 5, 1, 2, 5, 1, 2, 1, 10, 2, 4, 2, 2, 4, -5, -1, -2, -1, -1, -2, -5, -1, -2, -1, -1, -2, 1, 1]]⟩]

set_option maxHeartbeats 4000000 in
theorem residual_checked : residual.length = 8 ∧ residual.all Cut.check = true := by
  decide +kernel

theorem exclude_residual (p : Cut) (hp : p ∈ residual)
    (cs : List α) (len : cs.length = 23) (f : α → List Int)
    (h : Totals cs f p.target) (cover : ∀ c ∈ cs, f c ∈ p.support) : False :=
  p.exclude (List.all_eq_true.mp residual_checked.2 p hp) cs len f h cover

abbrev Rectangle := List (Fin 23) × List (Fin 23)

structure Layout where
  neighbors : List (List Nat)
  rectangles : List Rectangle

def Layout.gram (l : Layout) (i j : Fin 23) : Int :=
  if i = j then 23 else if j.val ∈ l.neighbors[i.val]?.getD [] then 3 else -1

def rectangleTotal (G : Fin 23 → Fin 23 → Int) (r : Rectangle) : Int :=
  (r.1.map fun i => (r.2.map fun j => G i j).sum).sum

def project (s : Fin 23 → α → Int) (rs : List Rectangle) (c : α) : List Int :=
  rs.map fun r => rowSum s r.1 c * rowSum s r.2 c

theorem project_totals (cs : List α) (s : Fin 23 → α → Int)
    (G : Fin 23 → Fin 23 → Int) (h : ∀ i j, dot cs (s i) (s j) = G i j)
    (rs : List Rectangle) :
    Totals cs (project s rs) (rs.map (rectangleTotal G)) := by
  induction rs with
  | nil => intro c _; rfl
  | cons r rs ih =>
    refine ⟨?_, ?_, ih⟩
    · intro c _
      exact List.cons_ne_nil _ _
    · exact gram_valid cs s r.1 r.2 G h

/-- Generated by tests/layouts.py in residual order. -/
def layouts : List Layout := [
  ⟨[[1, 2, 3, 4], [0, 2, 3, 4], [0, 1], [0, 1], [0, 1], [6, 7, 8, 9, 10], [5, 7, 8, 9, 10], [5, 6, 8, 9, 10], [5, 6, 7], [5, 6, 7], [5, 6, 7], [12, 13, 14, 15, 16], [11, 13, 14, 15, 16], [11, 12, 14, 15, 16], [11, 12, 13], [11, 12, 13], [11, 12, 13], [18, 19, 20, 21, 22], [17, 19, 20, 21, 22], [17, 18, 20, 21, 22], [17, 18, 19], [17, 18, 19], [17, 18, 19]],
     [([0, 1], [0, 1]), ([2, 3, 4], [0, 1]), ([2, 3, 4], [2, 3, 4])]⟩,
  ⟨[[1, 2, 3, 4], [0, 2, 3, 4], [0, 1, 3, 4], [0, 1, 2], [0, 1, 2], [6, 7, 8, 9], [5, 7, 8, 9], [5, 6, 8, 9], [5, 6, 7], [5, 6, 7], [11, 12, 13, 14], [10, 12, 13, 14], [10, 11, 13, 14], [10, 11, 12], [10, 11, 12], [16], [15], [18], [17], [20], [19], [22], [21]],
     [([3, 4], [0, 1, 2]), ([8, 9], [5, 6, 7]), ([13, 14], [10, 11, 12])]⟩,
  ⟨[[1, 2, 3, 4, 5], [0, 2, 3, 4], [0, 1, 3, 4], [0, 1, 2, 4], [0, 1, 2, 3], [0], [7, 8, 9, 10, 11, 12, 13, 14], [6, 8], [6, 7], [6, 10], [6, 9], [6, 12], [6, 11], [6, 14], [6, 13], [16, 17, 18, 19], [15, 17, 18, 19], [15, 16, 18, 19], [15, 16, 17, 19], [15, 16, 17, 18], [21, 22], [20, 22], [20, 21]],
     [([5], [0]), ([7, 8, 9, 10, 11, 12, 13, 14], [7, 8, 9, 10, 11, 12, 13, 14]), ([20, 21, 22], [0])]⟩,
  ⟨[[1, 2, 3, 4, 5], [0, 2, 3, 4, 5], [0, 1, 3], [0, 1, 2], [0, 1], [0, 1], [7, 8, 9, 10, 11, 12], [6, 8, 9, 10, 11, 12], [6, 7, 9, 10, 11], [6, 7, 8, 10, 11], [6, 7, 8, 9, 11], [6, 7, 8, 9, 10], [6, 7], [14, 15, 16, 17, 18, 19, 20], [13, 15, 16, 17, 18], [13, 14, 16, 17, 18], [13, 14, 15, 17, 18], [13, 14, 15, 16, 18], [13, 14, 15, 16, 17], [13], [13], [22], [21]],
     [([2, 3], [4, 5]), ([6, 7], [4, 5]), ([8, 9, 10, 11], [4, 5])]⟩,
  ⟨[[1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5], [0, 1, 3, 4, 5], [0, 1, 2, 4, 5], [0, 1, 2, 3, 5], [0, 1, 2, 3, 4], [0], [8, 9, 10, 11, 12, 13, 14], [7, 9, 10, 11, 12, 13, 14], [7, 8, 10, 11, 12, 13], [7, 8, 9, 11, 12, 13], [7, 8, 9, 10, 12, 13], [7, 8, 9, 10, 11, 13], [7, 8, 9, 10, 11, 12], [7, 8], [16, 17, 18], [15, 17, 18], [15, 16, 18], [15, 16, 17], [20, 21, 22], [19, 21, 22], [19, 20, 22], [19, 20, 21]],
     [([6], [0]), ([1, 2, 3, 4, 5], [0]), ([1, 2, 3, 4, 5], [6]), ([1, 2, 3, 4, 5], [1, 2, 3, 4, 5]), ([7, 8], [0]), ([7, 8], [6]), ([7, 8], [1, 2, 3, 4, 5]), ([7, 8], [7, 8]), ([14], [0]), ([14], [6]), ([14], [1, 2, 3, 4, 5]), ([14], [7, 8]), ([9, 10, 11, 12, 13], [0]), ([9, 10, 11, 12, 13], [6]), ([9, 10, 11, 12, 13], [1, 2, 3, 4, 5]), ([9, 10, 11, 12, 13], [14]), ([9, 10, 11, 12, 13], [9, 10, 11, 12, 13]), ([15, 16, 17, 18, 19, 20, 21, 22], [0]), ([15, 16, 17, 18, 19, 20, 21, 22], [6]), ([15, 16, 17, 18, 19, 20, 21, 22], [1, 2, 3, 4, 5])]⟩,
  ⟨[[1, 2, 3, 4, 5], [0, 2, 3, 4, 5], [0, 1, 3, 4, 5], [0, 1, 2, 4, 5], [0, 1, 2, 3, 5], [0, 1, 2, 3, 4], [7, 8, 9, 10], [6, 8, 9, 10], [6, 7, 9, 10], [6, 7, 8, 10], [6, 7, 8, 9], [12, 13, 14], [11, 13, 14, 15, 16], [11, 12, 14, 15, 16], [11, 12, 13, 15, 16], [12, 13, 14, 16, 17], [12, 13, 14, 15, 17], [15, 16, 18, 19, 20, 21, 22], [17, 19, 20, 21, 22], [17, 18, 20, 21, 22], [17, 18, 19, 21, 22], [17, 18, 19, 20, 22], [17, 18, 19, 20, 21]],
     [([12, 13, 14], [11]), ([17], [11]), ([0, 1, 2, 3, 4, 5], [11])]⟩,
  ⟨[[1, 2, 3, 4], [0, 2, 3, 4], [0, 1, 3, 4], [0, 1, 2, 4], [0, 1, 2, 3], [6, 7, 8, 9], [5, 7, 8, 9], [5, 6, 8, 9], [5, 6, 7, 9], [5, 6, 7, 8], [], [], [13, 14, 15, 16], [12, 14, 15, 16, 17], [12, 13, 15, 16, 17], [12, 13, 14, 16, 17], [12, 13, 14, 15, 17], [13, 14, 15, 16, 18, 19, 20], [17, 19, 20, 21, 22], [17, 18, 20, 21, 22], [17, 18, 19, 21, 22], [18, 19, 20, 22], [18, 19, 20, 21]],
     [([13, 14, 15, 16], [12]), ([13, 14, 15, 16], [13, 14, 15, 16]), ([17], [12]), ([17], [13, 14, 15, 16]), ([18, 19, 20], [12]), ([18, 19, 20], [13, 14, 15, 16]), ([18, 19, 20], [17]), ([21, 22], [12]), ([21, 22], [13, 14, 15, 16]), ([21, 22], [17]), ([21, 22], [18, 19, 20]), ([21, 22], [21, 22]), ([10, 11], [12]), ([10, 11], [13, 14, 15, 16]), ([10, 11], [17]), ([10, 11], [18, 19, 20]), ([10, 11], [21, 22])]⟩,
  ⟨[[1, 2, 3, 4], [0, 2, 3, 4], [0, 1, 3, 4], [0, 1, 2, 4], [0, 1, 2, 3], [6, 7, 8, 9, 10], [5, 7, 8, 9, 10], [5, 6, 8, 9, 10], [5, 6, 7, 9, 10], [5, 6, 7, 8, 10], [5, 6, 7, 8, 9, 11, 12], [10, 12, 13], [10, 11, 13], [11, 12, 14], [13, 15, 16], [14, 16, 17], [14, 15, 17], [15, 16, 18, 19, 20, 21, 22], [17, 19, 20, 21, 22], [17, 18, 20, 21, 22], [17, 18, 19, 21, 22], [17, 18, 19, 20, 22], [17, 18, 19, 20, 21]],
     [([5, 6, 7, 8, 9], [5, 6, 7, 8, 9]), ([10], [5, 6, 7, 8, 9]), ([11, 12], [5, 6, 7, 8, 9]), ([11, 12], [10]), ([11, 12], [11, 12]), ([13], [5, 6, 7, 8, 9]), ([13], [10]), ([13], [11, 12]), ([14], [5, 6, 7, 8, 9]), ([14], [10]), ([14], [11, 12]), ([14], [13]), ([15, 16], [5, 6, 7, 8, 9]), ([15, 16], [10]), ([15, 16], [11, 12]), ([15, 16], [13]), ([15, 16], [14]), ([15, 16], [15, 16]), ([17], [5, 6, 7, 8, 9]), ([17], [10]), ([17], [11, 12]), ([17], [13]), ([17], [14]), ([17], [15, 16]), ([18, 19, 20, 21, 22], [5, 6, 7, 8, 9]), ([18, 19, 20, 21, 22], [10]), ([18, 19, 20, 21, 22], [11, 12]), ([18, 19, 20, 21, 22], [13]), ([18, 19, 20, 21, 22], [14]), ([18, 19, 20, 21, 22], [15, 16]), ([18, 19, 20, 21, 22], [17]), ([18, 19, 20, 21, 22], [18, 19, 20, 21, 22])]⟩]

def matchesTarget (x : Layout × Cut) : Bool :=
  x.1.rectangles.map (rectangleTotal x.1.gram) == x.2.target

set_option maxHeartbeats 8000000 in
theorem layouts_checked : layouts.length = residual.length ∧
    (layouts.zip residual).all matchesTarget = true := by
  decide +kernel

/-- Only the projected column support remains to be supplied by the profile search. -/
theorem exclude_gram (l : Layout) (p : Cut) (hp : (l, p) ∈ layouts.zip residual)
    (cs : List α) (len : cs.length = 23) (s : Fin 23 → α → Int)
    (gram : ∀ i j, dot cs (s i) (s j) = l.gram i j)
    (cover : ∀ c ∈ cs, project s l.rectangles c ∈ p.support) : False := by
  have eq : l.rectangles.map (rectangleTotal l.gram) = p.target :=
    eq_of_beq (List.all_eq_true.mp layouts_checked.2 _ hp)
  have totals := project_totals cs s l.gram gram l.rectangles
  rw [eq] at totals
  exact exclude_residual p (List.of_mem_zip hp).2 cs len _ totals cover

/-- The minimum and maximum centered score on each projected support. -/
def ranges : List (Int × Int) :=
  [(92, 54924), (8556, 325128), (22218, 479274), (184, 211784),
   (127600, 127600), (1058, 79074), (1248, 1248), (932312, 932312)]

def Cut.gap (p : Cut) (z : List Int) : Int :=
  23 * weighted p.weights z - weighted p.weights p.target

def boundedGap (x : Cut × (Int × Int)) : Bool :=
  x.1.weights.length == x.1.target.length &&
    x.1.support.all fun z => decide (x.2.1 ≤ x.1.gap z ∧ x.1.gap z ≤ x.2.2)

set_option maxHeartbeats 8000000 in
theorem ranges_checked : ranges.length = residual.length ∧
    (residual.zip ranges).all boundedGap = true := by
  decide +kernel

def scale (a : Int) (v : List Int) := v.map (fun x => a * x)

theorem weighted_scale (w v : List Int) (a : Int) :
    weighted w (scale a v) = a * weighted w v := by
  induction w generalizing v with
  | nil => simp [weighted]
  | cons b w ih =>
    cases v with
    | nil => simp [scale, weighted]
    | cons x xs =>
      change b * (a * x) + weighted w (scale a xs) = a * (b * x + weighted w xs)
      rw [ih]
      grind

theorem gap_sum (p : Cut) (cs : List α) (f : α → List Int) (m : α → Int) :
    (cs.map fun c => m c * p.gap (f c)).sum =
      23 * (cs.map fun c => weighted p.weights (scale (m c) (f c))).sum -
      (cs.map m).sum * weighted p.weights p.target := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [weighted_scale, Cut.gap]
    grind

/-- Clear a common denominator d. Equal endpoints allow arbitrary signed masses. -/
theorem exclude_mixture (p : Cut) (lo hi : Int)
    (hp : (p, lo, hi) ∈ residual.zip ranges) (positive : 0 < lo)
    (cs : List α) (f : α → List Int) (m : α → Int) (d : Int) (hd : 0 < d)
    (mass : (cs.map m).sum = 23 * d)
    (moments : Totals cs (fun c => scale (m c) (f c)) (scale d p.target))
    (cover : ∀ c ∈ cs, f c ∈ p.support)
    (sign : lo = hi ∨ ∀ c ∈ cs, 0 ≤ m c) : False := by
  obtain ⟨size, bounds⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ranges_checked.2 _ hp)
  have total := weighted_total cs _ p.weights _ moments
    (by simpa [scale] using (show p.weights.length = p.target.length from eq_of_beq size))
  have zero := gap_sum p cs f m
  rw [total, weighted_scale, mass] at zero
  have lower : (cs.map m).sum * lo ≤ (cs.map fun c => m c * p.gap (f c)).sum := by
    clear mass moments total zero
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have h : lo ≤ p.gap (f c) ∧ p.gap (f c) ≤ hi :=
        of_decide_eq_true (List.all_eq_true.mp bounds _ (cover c (by simp)))
      simp only [List.mem_cons, forall_eq_or_imp] at cover sign
      simp only [List.map_cons, List.sum_cons, Int.add_mul]
      apply Int.add_le_add
      · rcases sign with eq | nn
        · simp only [show p.gap (f c) = lo by omega, Int.le_refl]
        · exact Int.mul_le_mul_of_nonneg_left h.1 nn.1
      · exact ih cover.2 (sign.imp_right And.right)
  rw [mass, zero, ← Int.mul_assoc] at lower
  have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 23) hd) positive
  omega

structure Budget where
  a : Int
  b : Int
  good : Int
  base : Int
  need : Int
  ambient : List (Int × Int)

def Budget.score (b : Budget) (z : Int × Int) := b.a * z.1 + b.b * z.2

def Budget.check (b : Budget) (p : Plane) : Bool :=
  decide (b.base < b.good ∧ 0 < b.need ∧
    b.score p.target < 23*b.good + (b.base-b.good)*(b.need-1)) &&
  (p.support.all fun z => decide (b.good ≤ b.score z)) &&
  (b.ambient.all fun z => decide (b.base ≤ b.score z))

-- Generated by python -B tests/defects.py --lean
set_option maxRecDepth 8192 in
def budgets : List Budget := [
  ⟨-6, -4, 4, -44, 1, [(-2, -8), (-2, -6), (-2, -4), (-2, -2), (-2, 0), (-2, 2), (-2, 4), (-2, 6), (-2, 8), (0, -8), (0, -6), (0, -4), (0, -2), (0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (2, -8), (2, -6), (2, -4), (2, -2), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8)]⟩,
  ⟨4, 16, 64, 0, 6, [(0, 0), (0, 4), (4, 0), (4, 4), (16, 0), (16, 4)]⟩,
  ⟨8, 8, 80, 16, 7, [(1, 1), (1, 9), (9, 1), (9, 9)]⟩,
  ⟨8, 4, 36, 4, 3, [(0, 1), (0, 9), (0, 25), (4, 1), (4, 9), (4, 25)]⟩,
  ⟨4, 2, 2, -10, 4, [(-1, -3), (-1, -1), (-1, 1), (-1, 3), (1, -3), (1, -1), (1, 1), (1, 3)]⟩,
  ⟨12, 4, 64, 0, 8, [(0, 0), (0, 4), (0, 16), (0, 36), (4, 0), (4, 4), (4, 16), (4, 36)]⟩,
  ⟨4, 8, 36, 4, 2, [(1, 0), (1, 4), (9, 0), (9, 4)]⟩,
  ⟨-2, 2, 0, -4, 2, [(-1, -1), (-1, 1), (1, -1), (1, 1)]⟩,
  ⟨-2, 4, 0, -32, 2, [(-8, -4), (-8, 4), (-4, -2), (-4, 2), (0, -4), (0, -2), (0, 0), (0, 2), (0, 4), (4, -2), (4, 2), (8, -4), (8, 4)]⟩,
  ⟨12, 4, 0, -64, 1, [(-2, -10), (-2, -6), (-2, -2), (-2, 2), (-2, 6), (-2, 10), (0, 0), (2, -10), (2, -6), (2, -2), (2, 2), (2, 6), (2, 10)]⟩,
  ⟨-2, 2, 0, -4, 2, [(-1, -1), (-1, 1), (1, -1), (1, 1)]⟩,
  ⟨16, 2, 16, -16, 2, [(-1, 0), (-1, 4), (-1, 16), (1, 0), (1, 4), (1, 16)]⟩,
  ⟨2, -2, 0, -4, 2, [(-1, -1), (-1, 1), (1, -1), (1, 1)]⟩,
  ⟨-8, 4, 20, -12, 5, [(-2, 1), (-2, 9), (0, 1), (0, 9), (2, 1), (2, 9)]⟩,
  ⟨-2, 2, 0, -4, 2, [(-1, -1), (-1, 1), (1, -1), (1, 1)]⟩,
  ⟨8, 2, 10, -6, 2, [(-1, 1), (-1, 9), (1, 1), (1, 9)]⟩,
  ⟨-2, 2, 0, -16, 2, [(-4, -4), (-4, 4), (-2, -2), (-2, 2), (0, 0), (2, -2), (2, 2), (4, -4), (4, 4)]⟩,
  ⟨-2, 2, 0, -24, 1, [(-2, -10), (-2, -8), (-2, -6), (-2, -4), (-2, -2), (-2, 0), (-2, 2), (-2, 4), (-2, 6), (-2, 8), (-2, 10), (0, -10), (0, -8), (0, -6), (0, -4), (0, -2), (0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (2, -10), (2, -8), (2, -6), (2, -4), (2, -2), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10)]⟩,
  ⟨-2, -2, 0, -12, 1, [(-3, -3), (-3, 3), (-1, -1), (-1, 1), (1, -1), (1, 1), (3, -3), (3, 3)]⟩,
  ⟨2, -8, 10, -6, 3, [(1, -1), (1, 1), (9, -1), (9, 1)]⟩,
  ⟨-8, 4, -48, -224, 1, [(0, 0), (4, -12), (4, -8), (4, -4), (4, 0), (4, 4), (4, 8), (4, 12), (16, -24), (16, -16), (16, -8), (16, 0), (16, 8), (16, 16), (16, 24)]⟩,
  ⟨4, 4, 0, -48, 1, [(-2, -10), (-2, -6), (-2, -2), (-2, 2), (-2, 6), (-2, 10), (0, 0), (2, -10), (2, -6), (2, -2), (2, 2), (2, 6), (2, 10)]⟩,
  ⟨-4, 4, -8, -40, 2, [(0, -6), (0, -4), (0, -2), (0, 0), (0, 2), (0, 4), (0, 6), (4, -6), (4, -4), (4, -2), (4, 0), (4, 2), (4, 4), (4, 6)]⟩,
  ⟨-2, 2, 0, -8, 2, [(-2, -2), (-2, 2), (0, 0), (2, -2), (2, 2)]⟩,
  ⟨12, 8, 24, -120, 4, [(-4, -9), (-4, -7), (-4, -5), (-4, -3), (-4, -1), (-4, 1), (-4, 3), (-4, 5), (-4, 7), (-4, 9), (0, -9), (0, -7), (0, -5), (0, -3), (0, -1), (0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (4, -9), (4, -7), (4, -5), (4, -3), (4, -1), (4, 1), (4, 3), (4, 5), (4, 7), (4, 9)]⟩,
  ⟨-2, 4, 0, -32, 2, [(-8, -4), (-8, 4), (-4, -2), (-4, 2), (0, -4), (0, -2), (0, 0), (0, 2), (0, 4), (4, -2), (4, 2), (8, -4), (8, 4)]⟩,
  ⟨-4, 16, 0, -128, 3, [(0, 0), (4, -2), (4, 2), (16, -4), (16, 4)]⟩,
  ⟨4, -16, 48, -80, 4, [(0, -5), (0, -3), (0, -1), (0, 1), (0, 3), (0, 5), (4, -5), (4, -3), (4, -1), (4, 1), (4, 3), (4, 5), (16, -5), (16, -3), (16, -1), (16, 1), (16, 3), (16, 5)]⟩,
  ⟨-6, -2, 4, -56, 1, [(-1, -25), (-1, -15), (-1, -9), (-1, -5), (-1, -3), (-1, -1), (-1, 1), (-1, 3), (-1, 5), (-1, 9), (-1, 15), (-1, 25), (1, -25), (1, -15), (1, -9), (1, -5), (1, -3), (1, -1), (1, 1), (1, 3), (1, 5), (1, 9), (1, 15), (1, 25)]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem budgets_checked : budgets.length = planes.length ∧
    (budgets.zip planes).all (fun t => t.1.check t.2) = true := by
  decide +kernel

def defect (p : Plane) (z : Int × Int) : Int := if z ∈ p.support then 0 else 1

theorem defect_bound (b : Budget) (p : Plane) (hp : (b,p) ∈ budgets.zip planes)
    (cs : List α) (len : cs.length = 23) (x y : α → Int)
    (hx : (cs.map x).sum = p.target.1) (hy : (cs.map y).sum = p.target.2)
    (cover : ∀ c ∈ cs, (x c, y c) ∈ b.ambient) :
    b.need ≤ (cs.map fun c => defect p (x c, y c)).sum := by
  have h := List.all_eq_true.mp budgets_checked.2 _ hp
  change b.check p = true at h
  simp only [Budget.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨lt, _, strict⟩, good⟩, base⟩ := h
  have lower :
      (cs.length : Int)*b.good + (b.base-b.good)*(cs.map fun c => defect p (x c, y c)).sum ≤
      b.a*(cs.map x).sum + b.b*(cs.map y).sum := by
    clear len hx hy
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have point : b.good + (b.base-b.good)*defect p (x c, y c) ≤ b.score (x c, y c) := by
        unfold defect
        split
        · next mem =>
            simpa using (of_decide_eq_true (List.all_eq_true.mp good _ mem) :
              b.good ≤ b.score (x c, y c))
        · rw [Int.mul_one, show b.good + (b.base - b.good) = b.base by omega]
          exact (of_decide_eq_true (List.all_eq_true.mp base _ (cover c (by simp))) :
              b.base ≤ b.score (x c, y c))
      have tail := ih fun u hu => cover u (List.mem_cons_of_mem _ hu)
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one, List.map_cons,
        List.sum_cons, Int.add_mul, Int.one_mul, Int.mul_add]
      change b.good + (b.base-b.good)*defect p (x c, y c) ≤ b.a*x c + b.b*y c at point
      omega
  rw [hx, hy, len] at lower
  change (23 : Int)*_ + _ ≤ b.score p.target at lower
  apply Int.le_of_not_gt
  intro small
  have sub := Int.mul_le_mul_of_nonpos_left (show b.base-b.good ≤ 0 by omega)
    (Int.le_sub_one_of_lt small)
  omega

def witnesses : List (List (Nat × Int × Int)) := [
  [(1, (2, 8)), (10, (2, -4)), (12, (-2, 2))],
  [(6, (0, 0)), (6, (16, 0)), (11, (0, 4))],
  [(7, (1, 1)), (8, (9, 1)), (8, (1, 9))],
  [(3, (0, 1)), (11, (4, 1)), (9, (0, 9))],
  [(1, (1, -3)), (3, (-1, -3)), (12, (1, -1)), (7, (-1, 3))],
  [(8, (0, 0)), (11, (4, 4)), (4, (0, 16))],
  [(2, (1, 0)), (8, (9, 0)), (13, (1, 4))],
  [(2, (1, -1)), (11, (1, 1)), (10, (-1, -1))],
  [(2, (8, -4)), (11, (4, 2)), (1, (0, 0)), (9, (-4, -2))],
  [(1, (-2, -10)), (11, (2, -6)), (11, (-2, 6))],
  [(2, (1, -1)), (11, (1, 1)), (10, (-1, -1))],
  [(2, (-1, 0)), (13, (1, 0)), (8, (-1, 16))],
  [(2, (-1, 1)), (11, (1, 1)), (10, (-1, -1))],
  [(5, (2, 1)), (8, (2, 9)), (10, (-2, 1))],
  [(2, (1, -1)), (11, (1, 1)), (10, (-1, -1))],
  [(2, (-1, 1)), (13, (1, 1)), (8, (-1, 9))],
  [(2, (4, -4)), (11, (4, 4)), (10, (-4, -4))],
  [(1, (2, -6)), (10, (2, 2)), (12, (-2, -2))],
  [(1, (3, 3)), (12, (3, -3)), (10, (-3, 3))],
  [(3, (1, 1)), (8, (9, 1)), (12, (1, -1))],
  [(1, (16, 8)), (2, (16, 24)), (20, (4, -4))],
  [(1, (2, -6)), (12, (2, -2)), (10, (-2, 2))],
  [(1, (4, -2)), (1, (4, -6)), (11, (4, 2)), (10, (0, -2))],
  [(2, (2, -2)), (11, (2, 2)), (10, (-2, -2))],
  [(1, (4, -9)), (3, (-4, -9)), (12, (4, -3)), (7, (-4, 9))],
  [(2, (8, -4)), (7, (8, 4)), (2, (0, 0)), (12, (-4, -2))],
  [(3, (16, -4)), (4, (4, 2)), (4, (16, 4)), (12, (0, 0))],
  [(4, (0, 5)), (8, (16, 1)), (11, (0, -3))],
  [(1, (1, 15)), (1, (-1, -1)), (10, (1, -5)), (11, (-1, 1))]]

abbrev Point := Int × Int

def expandRuns (runs : List (Nat × Point)) : List Point :=
  runs.flatMap fun t => List.replicate t.1 t.2

def Attains (b : Budget) (p : Plane) (zs : List Point) : Prop :=
  zs.length = 23 ∧ (zs.map Prod.fst).sum = p.target.1 ∧
  (zs.map Prod.snd).sum = p.target.2 ∧
  (∀ z ∈ zs, z ∈ b.ambient) ∧ (zs.map (defect p)).sum = b.need

def matchesRuns : List (Budget × Plane) → List (List (Nat × Point)) → Bool
  | [], [] => true
  | (b,p) :: ts, r :: rs =>
    let zs := expandRuns r
    (decide (zs.length = 23 ∧ (zs.map Prod.fst).sum = p.target.1 ∧
      (zs.map Prod.snd).sum = p.target.2 ∧ (zs.map (defect p)).sum = b.need) &&
      zs.all (fun z => decide (z ∈ b.ambient))) && matchesRuns ts rs
  | _, _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witnesses_checked : matchesRuns (budgets.zip planes) witnesses = true := by
  decide +kernel

private theorem extractWitness (ts : List (Budget × Plane)) (rs : List (List (Nat × Point)))
    (ok : matchesRuns ts rs = true) (t : Budget × Plane) (mem : t ∈ ts) :
    ∃ zs, Attains t.1 t.2 zs := by
  induction ts generalizing rs with
  | nil => simp at mem
  | cons u ts ih =>
    cases rs with
    | nil => simp [matchesRuns] at ok
    | cons r rs =>
      simp only [matchesRuns, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases List.mem_cons.mp mem with eq | tail
      · subst t
        obtain ⟨⟨⟨len, hx, hy, cost⟩, cover⟩, _⟩ := ok
        exact ⟨expandRuns r, len, hx, hy,
          fun z hz => of_decide_eq_true (List.all_eq_true.mp cover z hz), cost⟩
      · exact ih rs ok.2 tail

/-- The lower bound in defect_bound is attained in the projected problem. -/
theorem defect_attained (b : Budget) (p : Plane) (hp : (b,p) ∈ budgets.zip planes) :
    ∃ zs, Attains b p zs :=
  extractWitness _ _ witnesses_checked (b,p) hp

def excess (b : Budget) (p : Plane) (z : Point) : Int :=
  b.score z - (b.good + (b.base-b.good)*defect p z)

theorem optimal_excess (b : Budget) (p : Plane) (hp : (b,p) ∈ budgets.zip planes)
    (zs : List Point) (opt : Attains b p zs) (z : Point) (hz : z ∈ zs) :
    0 ≤ excess b p z ∧
    excess b p z ≤ b.score p.target - (23*b.good + (b.base-b.good)*b.need) := by
  have h := List.all_eq_true.mp budgets_checked.2 _ hp
  change b.check p = true at h
  simp only [Budget.check, Bool.and_eq_true] at h
  obtain ⟨⟨_, good⟩, base⟩ := h
  obtain ⟨len, hx, hy, cover, cost⟩ := opt
  have pos : ∀ u ∈ zs, 0 ≤ excess b p u := by
    intro u hu
    unfold excess defect
    split
    · next mem =>
        have lo : b.good ≤ b.score u := of_decide_eq_true (List.all_eq_true.mp good u mem)
        simp only [Int.mul_zero]
        omega
    · have lo : b.base ≤ b.score u :=
        of_decide_eq_true (List.all_eq_true.mp base u (cover u hu))
      rw [Int.mul_one]
      omega
  refine ⟨pos z hz, ?_⟩
  have total : (zs.map (excess b p)).sum =
      b.a*(zs.map Prod.fst).sum + b.b*(zs.map Prod.snd).sum -
      ((zs.length : Int)*b.good + (b.base-b.good)*(zs.map (defect p)).sum) := by
    clear len hx hy cover cost pos hz
    induction zs with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_add,
        Int.natCast_one, Int.mul_add, Int.add_mul, Int.one_mul]
      unfold excess Budget.score
      omega
  rw [hx, hy, len, cost] at total
  change _ = b.score p.target - (23*b.good + (b.base-b.good)*b.need) at total
  rw [← total]
  clear len hx hy cover cost total
  suffices 0 ≤ (zs.map (excess b p)).sum ∧
      (z ∈ zs → excess b p z ≤ (zs.map (excess b p)).sum) from this.2 hz
  clear hz
  induction zs with
  | nil => simp
  | cons u us ih =>
    have head := pos u (by simp)
    obtain ⟨nonneg, bound⟩ := ih fun v hv => pos v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro (rfl | mem)
    · omega
    · have := bound mem
      omega

structure Price where
  a : Int
  b : Int
  c : Int
  scale : Int
  den : Int
  runs : List (Int × Point)

-- Generated by python -B tests/fractional.py --lean
def prices : List Price := [
  ⟨3, 2, 2, 24, 1, [(12, (-2, 2)), (10, (2, -4)), (1, (2, 8))]⟩,
  ⟨-1, -4, 16, 16, 1, [(6, (0, 0)), (11, (0, 4)), (6, (16, 0))]⟩,
  ⟨-1, -1, 10, 8, 1, [(7, (1, 1)), (8, (1, 9)), (8, (9, 1))]⟩,
  ⟨-2, -1, 9, 8, 1, [(3, (0, 1)), (9, (0, 9)), (11, (4, 1))]⟩,
  ⟨-2, -1, 1, 6, 3, [(10, (-1, -3)), (20, (-1, 3)), (39, (1, -1))]⟩,
  ⟨-3, -1, 16, 16, 1, [(8, (0, 0)), (4, (0, 16)), (11, (4, 4))]⟩,
  ⟨-1, -2, 9, 8, 1, [(2, (1, 0)), (13, (1, 4)), (8, (9, 0))]⟩,
  ⟨1, -1, 0, 2, 1, [(10, (-1, -1)), (2, (1, -1)), (11, (1, 1))]⟩,
  ⟨1, -2, 0, 16, 2, [(19, (-4, -2)), (23, (4, 2)), (4, (8, -4))]⟩,
  ⟨-3, -1, 0, 16, 1, [(1, (-2, -10)), (22, (0, 0))]⟩,
  ⟨1, -1, 0, 2, 1, [(10, (-1, -1)), (2, (1, -1)), (11, (1, 1))]⟩,
  ⟨-8, -1, 8, 16, 1, [(2, (-1, 0)), (8, (-1, 16)), (13, (1, 0))]⟩,
  ⟨-1, 1, 0, 2, 1, [(10, (-1, -1)), (2, (-1, 1)), (11, (1, 1))]⟩,
  ⟨2, -1, 5, 8, 1, [(10, (-2, 1)), (5, (2, 1)), (8, (2, 9))]⟩,
  ⟨1, -1, 0, 2, 1, [(10, (-1, -1)), (2, (1, -1)), (11, (1, 1))]⟩,
  ⟨-4, -1, 5, 8, 1, [(2, (-1, 1)), (8, (-1, 9)), (13, (1, 1))]⟩,
  ⟨1, -1, 0, 8, 3, [(19, (-4, -4)), (44, (2, 2)), (6, (4, -4))]⟩,
  ⟨1, -1, 0, 12, 3, [(5, (-2, -2)), (62, (0, 0)), (2, (2, -10))]⟩,
  ⟨1, 1, 0, 6, 1, [(4, (-3, 3)), (18, (1, -1)), (1, (3, 3))]⟩,
  ⟨-1, 4, 5, 8, 1, [(12, (1, -1)), (3, (1, 1)), (8, (9, 1))]⟩,
  ⟨7, -3, -40, 144, 3, [(60, (4, -4)), (1, (16, -24)), (8, (16, 24))]⟩,
  ⟨-1, -1, 0, 12, 3, [(1, (-2, -10)), (29, (-2, 2)), (39, (2, -2))]⟩,
  ⟨1, -1, -2, 8, 2, [(20, (0, -2)), (3, (4, -6)), (23, (4, 2))]⟩,
  ⟨1, -1, 0, 4, 1, [(10, (-2, -2)), (2, (2, -2)), (11, (2, 2))]⟩,
  ⟨-3, -2, 6, 36, 3, [(10, (-4, -9)), (20, (-4, 9)), (39, (4, -3))]⟩,
  ⟨1, -2, 0, 16, 3, [(40, (-4, -2)), (6, (8, -4)), (23, (8, 4))]⟩,
  ⟨1, -4, 0, 32, 2, [(30, (0, 0)), (5, (16, -4)), (11, (16, 4))]⟩,
  ⟨-1, 4, 12, 32, 1, [(11, (0, -3)), (4, (0, 5)), (8, (16, 1))]⟩,
  ⟨3, 1, 2, 30, 5, [(60, (-1, 1)), (52, (1, -5)), (3, (1, 25))]⟩]

abbrev Mix := List (Int × Point)

def integralOf (ms : Mix) (f : Point → Int) :=
  (ms.map fun r => r.1 * f r.2).sum

def Feasible (b : Budget) (p : Plane) (ms : Mix) (d : Int) : Prop :=
  0 < d ∧ ms.all (fun r => decide (0 ≤ r.1 ∧ r.2 ∈ b.ambient)) = true ∧
  (ms.map Prod.fst).sum = 23*d ∧ integralOf ms Prod.fst = d*p.target.1 ∧
  integralOf ms Prod.snd = d*p.target.2

instance (b : Budget) (p : Plane) (ms : Mix) (d : Int) :
    Decidable (Feasible b p ms d) := by unfold Feasible; infer_instance

def Price.value (q : Price) (p : Plane) :=
  q.a*p.target.1 + q.b*p.target.2 + 23*q.c

def Price.check (q : Price) (b : Budget) (p : Plane) : Bool :=
  decide (0 < q.scale ∧ (b.need-1)*q.scale < q.value p ∧ q.value p ≤ b.need*q.scale ∧
    Feasible b p q.runs q.den ∧
    q.scale * integralOf q.runs (defect p) = q.den * q.value p) &&
  b.ambient.all fun z => decide (q.a*z.1 + q.b*z.2 + q.c ≤ q.scale * defect p z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem prices_checked : prices.length = 29 ∧
    (prices.zip (budgets.zip planes)).all (fun r => r.1.check r.2.1 r.2.2) = true := by
  decide +kernel

theorem fractional_optimum (q : Price) (b : Budget) (p : Plane)
    (hp : (q,b,p) ∈ prices.zip (budgets.zip planes)) :
    0 < q.scale ∧ (b.need-1)*q.scale < q.value p ∧ q.value p ≤ b.need*q.scale ∧
    Feasible b p q.runs q.den ∧
    q.scale * integralOf q.runs (defect p) = q.den * q.value p ∧
    ∀ ms d, Feasible b p ms d → d * q.value p ≤ q.scale * integralOf ms (defect p) := by
  have h := List.all_eq_true.mp prices_checked.2 _ hp
  change q.check b p = true at h
  simp only [Price.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨pos, lo, hi, valid, eq⟩, dual⟩ := h
  refine ⟨pos, lo, hi, valid, eq, ?_⟩
  rintro ms d ⟨_, cover, mass, x, y⟩
  have bound : q.a * integralOf ms Prod.fst + q.b * integralOf ms Prod.snd +
      q.c * (ms.map Prod.fst).sum ≤ q.scale * integralOf ms (defect p) := by
    clear mass x y
    induction ms with
    | nil => simp [integralOf]
    | cons r rs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at cover
      have step := Int.mul_le_mul_of_nonneg_left
        (of_decide_eq_true (List.all_eq_true.mp dual r.2 cover.1.2)) cover.1.1
      have tail := ih cover.2
      simp only [integralOf, List.map_cons, List.sum_cons] at tail ⊢
      grind
  rw [mass, x, y] at bound
  unfold Price.value
  grind

end Hadamard.Forest

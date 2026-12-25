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

end Hadamard.Forest

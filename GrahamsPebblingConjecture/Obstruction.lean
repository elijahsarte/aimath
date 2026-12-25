import Placement

namespace Pebbling.Token.Graph

namespace Obstruction

abbrev Weight := Nat → Nat → Nat

def total (V : List Nat) (w : Weight) (a : Board) :=
  (V.map fun i => w i (a i)).sum

private theorem change (V : List Nat) (w : Weight) (a b : Board) (x : Nat)
    (u : V.Nodup) (m : x ∈ V) (same : ∀ i, i ≠ x → a i = b i) :
    total V w a + w x (b x) = total V w b + w x (a x) := by
  induction V with
  | nil => simp at m
  | cons i V ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp u
    simp only [total,List.map_cons,List.sum_cons] at *
    by_cases e : i = x
    · subst i
      have eq : (V.map fun j => w j (a j)) = V.map fun j => w j (b j) := by
        apply List.map_congr_left
        intro j hj
        rw [same j (by rintro rfl; contradiction)]
      rw [eq]
      omega
    · specialize ih t (by grind)
      rw [same i e]
      omega

variable {adj : Nat → Nat → Prop} {V : List Nat} {r c : Nat}

/-- A local check suffices even for loops and moves out of the root. -/
theorem monotone (u : V.Nodup) (closed : ∀ x y, adj x y → x ∈ V ∧ y ∈ V)
    (w : Weight) (cost : ∀ x y, adj x y → ∀ i j,
      w x i + w y (j+1) ≤ w x (i+2) + w y j)
    {a b} (p : Reach adj a b) : total V w b ≤ total V w a := by
  induction p with
  | refl => exact Nat.le_refl _
  | trans _ _ ih ih' => exact Nat.le_trans ih' ih
  | @step x y a edge =>
    obtain ⟨hx,hy⟩ := closed x y edge
    have s := change V w (add (add (unit x) (unit x)) a) a x u hx
      (by intro i hi; simp [add,unit,hi])
    have t := change V w (add (unit y) a) a y u hy
      (by intro i hi; simp [add,unit,hi])
    rw [show add (add (unit x) (unit x)) a x = a x + 2 by simp [add,unit]; omega] at s
    rw [show add (unit y) a y = a y + 1 by simp [add,unit,Nat.add_comm]] at t
    have := cost x y edge (a x) (a y)
    omega

def pairWeight (r : Nat) : Weight := fun i n => if i = r then n else n/2

def cornerWeight (r c : Nat) (E : List Nat) : Weight := fun i n =>
  if i = r then 4*n else if i = c then n else if i ∈ E then 2*n else 4*(n-1)

private theorem cornerCost {E : List Nat} (rc : r ≠ c) (re : r ∉ E)
    (out : ∀ y, adj c y → y ∈ E) (x y : Nat) (h : adj x y) (i j : Nat) :
    cornerWeight r c E x i + cornerWeight r c E y (j+1) ≤
    cornerWeight r c E x (i+2) + cornerWeight r c E y j := by
  by_cases e : x = c
  · subst x
    have m := out y h
    have ne : y ≠ r := by grind
    simp [cornerWeight,Ne.symm rc,ne,m]
    split <;> omega
  · simp only [cornerWeight,ite_eq_right e]
    repeat' first | omega | split

private theorem constantSum (L : List Nat) (f : Nat → Nat) (n : Nat)
    (h : ∀ i ∈ L, f i = n) : (L.map f).sum = L.length*n := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,h i (by simp),ih (by grind),List.length_cons,
      Nat.succ_mul,Nat.add_comm]

/-- The wide-exit construction uses only the global pair count.
The concentrated construction constrains only arcs leaving c. -/
theorem sharp {E D : List Nat} (k : Nat)
    (u : (r::c::(E ++ D)).Nodup)
    (closed : ∀ x y, adj x y → x ∈ r::c::(E ++ D) ∧ y ∈ r::c::(E ++ D))
    (out : ∀ y, adj c y → y ∈ E) :
    ∃ a : Board, a r = 0 ∧ (∀ i, i ∉ r::c::(E ++ D) → a i = 0) ∧
      total (r::c::(E ++ D)) (fun _ n => n) a =
        1 + E.length + D.length + max (2*k) (4*k+2-E.length) ∧
      ∀ b, Reach adj a b → b r ≤ k := by
  have facts := u
  simp [List.nodup_cons,List.nodup_append] at facts
  have rc : r ≠ c := by grind
  have re : r ∉ E := by grind
  have dis : ∀ i ∈ D, i ∉ E := by grind
  by_cases wide : 2*k+2 ≤ E.length
  · let a : Board := fun i => if i = c then 2*k+1 else if i ∈ E ++ D then 1 else 0
    have one : ∀ i ∈ E ++ D, a i = 1 := by
      intro i hi
      simp only [a,hi,show i ≠ c by grind,↓reduceIte]
    have ar : a r = 0 := by simp [a,rc]; grind
    have ac : a c = 2*k+1 := by simp [a]
    refine ⟨a,ar,by intro i hi; simp [a]; grind,?_,?_⟩
    · simp only [total,List.map_cons,List.sum_cons,ar,ac,constantSum _ a 1 one,
        List.length_append,Nat.mul_one]
      omega
    · intro b p
      have z := monotone u closed (pairWeight r)
        (by intros; unfold pairWeight; repeat' first | omega | split) p
      have zero := constantSum (E ++ D) (fun i => pairWeight r i (a i)) 0
        (by intro i hi; simp [pairWeight,one i hi,show i ≠ r by grind])
      simp only [total,List.map_cons,List.sum_cons,ar,ac,zero,Nat.mul_zero] at z
      simp [pairWeight,Ne.symm rc] at z
      omega
  · let a : Board := fun i => if i = c then 4*k+3 else if i ∈ D then 1 else 0
    have ar : a r = 0 := by simp [a,rc]; grind
    have ac : a c = 4*k+3 := by simp [a]
    have empty : ∀ i ∈ E, a i = 0 := by intro i hi; simp [a]; grind
    have one : ∀ i ∈ D, a i = 1 := by intro i hi; simp [a,hi,show i ≠ c by grind]
    refine ⟨a,ar,by intro i hi; simp [a]; grind,?_,?_⟩
    · simp only [total,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
        ar,ac,constantSum E a 0 empty,constantSum D a 1 one,Nat.mul_one,Nat.mul_zero]
      omega
    · intro b p
      have z := monotone u closed _ (cornerCost rc re out) p
      have zero := constantSum (E ++ D) (fun i => cornerWeight r c E i (a i)) 0 (by
        intro i hi
        have nr : i ≠ r := by grind
        have nc : i ≠ c := by grind
        rcases List.mem_append.mp hi with e|d
        · simp [cornerWeight,nr,nc,e,empty i e]
        · simp [cornerWeight,nr,nc,dis i d,one i d])
      simp only [total,List.map_cons,List.sum_cons,ar,ac,zero,Nat.mul_zero] at z
      simp [cornerWeight,Ne.symm rc] at z
      omega


def labels (a : Board) : List Nat → List Nat
  | [] => []
  | i::L => List.replicate (a i) i ++ labels a L

private theorem encode (a : Board) (L : List Nat) (u : L.Nodup) :
    labels a L ⊆ L ∧ (labels a L).length = total L (fun _ n => n) a ∧
    ∀ i, piles (labels a L) i = if i ∈ L then a i else 0 := by
  induction L with
  | nil => simp [labels,total,piles]
  | cons x L ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp u
    obtain ⟨s,l,e⟩ := ih t
    refine ⟨?_,?_,?_⟩
    · intro i hi
      simp [labels,List.mem_replicate] at hi
      grind
    · simp [labels,l,total]
    · intro i
      unfold piles at *
      simp only [labels,List.count_append,List.count_replicate,e,List.mem_cons,beq_iff_eq]
      grind

theorem upperQuota {E M F : List Nat} {mask : Nat → List Nat} {p : Nat}
    (k : Nat) (pos : 1 ≤ p) (degree : E.length = p+1)
    (u : (r::c::(E ++ (M ++ F))).Nodup)
    (near : ∀ v ∈ E ++ M, adj v r)
    (paths : ∀ x ∈ c::F, ∀ v ∈ mask x, adj x v ∧ v ∈ E ++ M)
    (width : ∀ x ∈ c::F, (mask x).Nodup ∧ p+1 ≤ (mask x).length) :
    let L := r::c::(E ++ (M ++ F))
    let size := total L (fun _ n => n)
    let B := L.length - 1 + max (2*k) (4*k+2-E.length)
    ∀ a, B < size a → ∃ b, Reach adj a b ∧ k < b r := by
  intro L size B
  intro a big
  by_cases win : k < a r
  · exact ⟨_,.refl _,win⟩
  have facts := u
  simp [List.nodup_cons,List.nodup_append] at facts
  obtain ⟨m,l,e⟩ := encode a (E ++ M) (by simp [List.nodup_append]; grind)
  obtain ⟨f,j,g⟩ := encode a (c::F) (by simp; grind)
  let keep : Board := fun i => if i ∈ E ++ M ∨ i ∈ c::F then 0 else a i
  have ar : keep r = a r := by simp [keep]; grind
  have eq : a = add keep (add (piles (labels a (E ++ M))) (piles (labels a (c::F)))) := by
    funext i
    simp only [add,e,g,keep,List.mem_append,List.mem_cons]
    grind
  obtain ⟨b,h,w⟩ := placement (k := k-a r) m f near paths pos width (by
    rw [l,j]
    simp only [B,size,L,total,List.length_cons,List.length_append,List.map_cons,
      List.map_append,List.sum_cons,List.sum_append] at big ⊢
    omega) keep
  rw [← eq] at h
  exact ⟨b,h,by omega⟩

/-- E are the corner exits, M the remaining middle vertices and F the
remaining far vertices. The quota counts stock already at the root. -/
theorem exactQuota {E M F : List Nat} {mask : Nat → List Nat} {p : Nat}
    (k : Nat) (pos : 1 ≤ p) (degree : E.length = p+1)
    (u : (r::c::(E ++ (M ++ F))).Nodup)
    (closed : ∀ x y, adj x y → x ∈ r::c::(E ++ (M ++ F)) ∧ y ∈ r::c::(E ++ (M ++ F)))
    (out : ∀ y, adj c y → y ∈ E)
    (near : ∀ v ∈ E ++ M, adj v r)
    (paths : ∀ x ∈ c::F, ∀ v ∈ mask x, adj x v ∧ v ∈ E ++ M)
    (width : ∀ x ∈ c::F, (mask x).Nodup ∧ p+1 ≤ (mask x).length) :
    let L := r::c::(E ++ (M ++ F))
    let size := total L (fun _ n => n)
    let B := L.length - 1 + max (2*k) (4*k+2-E.length)
    (∃ a, size a = B ∧ a r = 0 ∧ (∀ i, i ∉ L → a i = 0) ∧
      ∀ b, Reach adj a b → b r ≤ k) ∧
    (∀ a, B < size a → ∃ b, Reach adj a b ∧ k < b r) := by
  intro L size B
  constructor
  · obtain ⟨a,z,s,w,h⟩ := sharp k u closed out
    exact ⟨a,by unfold B size L; simp only [w,List.length_cons,List.length_append]; omega,z,s,h⟩
  exact upperQuota k pos degree u near paths width

end Obstruction
end Pebbling.Token.Graph

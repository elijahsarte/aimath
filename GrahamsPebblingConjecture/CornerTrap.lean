import Init

/-! Lower certificates for a root opposite a corner of arbitrary positive degree.
Forget vertex identities, allowing all edges except those from the
corner to vertices other than its two neighbors. -/
namespace Pebbling.Corner

inductive Kind where
  | corner | neighbor | root | other
open Kind

abbrev Board := List (Kind × Nat)

def allowed (a b : Kind) : Prop :=
  (a = corner → b = neighbor) ∧ (b = corner → a = neighbor)

def credit : Kind → Nat → Nat
  | corner, x => x
  | neighbor, x => 2*x
  | root, x => 4*x
  | other, x => 4*(x-1)

def value (s : Board) := (s.map (fun p => credit p.1 p.2)).sum

theorem perm_value {s t : Board} (h : s.Perm t) : value s = value t := by
  induction h with
  | nil => rfl
  | cons _ _ ih | swap =>
    simp only [value,List.map_cons,List.sum_cons] at *
    omega
  | trans _ _ h k => exact h.trans k

inductive Play : Board → Board → Prop
  | stop (s) : Play s s
  | move {s t u rest : Board} {a b : Kind} {x y : Nat} :
      allowed a b →
      s.Perm ((a,x+2)::(b,y)::rest) →
      t.Perm ((a,x)::(b,y+1)::rest) →
      Play t u → Play s u

theorem Play.bound {s t} (p : Play s t) : value t ≤ value s := by
  induction p with
  | stop => exact Nat.le_refl _
  | @move s t u rest a b x y edge before after _ ih =>
    apply Nat.le_trans ih
    rw [perm_value before, perm_value after]
    simp only [value,List.map_cons,List.sum_cons]
    cases a <;> cases b <;> simp [allowed,credit] at * <;> omega

/-- One chosen leaf in each star singles out a square. All vertices
outside that square start with one pebble apiece. -/
def trap (outside k : Nat) : Board :=
  (corner,4*k+3)::(neighbor,0)::(neighbor,0)::(root,0)::
    List.replicate outside (other,1)

def wideTrap (degree outside k : Nat) : Board :=
  (corner,4*k+3)::(List.replicate degree (neighbor,0) ++
    (root,0)::List.replicate outside (other,1))

theorem wide_bound {d n k x : Nat} {s : Board} (p : Play (wideTrap d n k) s)
    (h : (root,x) ∈ s) : x ≤ k := by
  have lower : 4*x ≤ value s := by
    clear p
    induction s with
    | nil => simp at h
    | cons a s ih =>
      simp only [List.mem_cons] at h
      simp only [value,List.map_cons,List.sum_cons] at *
      rcases h with e|e
      · subst a
        simp [credit]
      · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)
  have zero : value (List.replicate n (other,1)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate_succ,value,credit] at ih ⊢
  have empty : value (List.replicate d (neighbor,0)) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ,value,credit] at ih ⊢
  have upper := p.bound
  simp only [wideTrap,value,List.map_cons,List.sum_cons,credit,List.map_append,
    List.sum_append] at upper zero empty lower
  omega

theorem trap_bound {n k x : Nat} {s : Board} (p : Play (trap n k) s)
    (h : (root,x) ∈ s) : x ≤ k := by
  exact wide_bound (d := 2) (n := n) (k := k) p h

/-- Stars with m+1 and n+1 leaves, quota k+1. -/
theorem trap_size (m n k : Nat) :
    let s := trap (m*(n+2)+2*n) k
    s.length = (m+2)*(n+2) ∧
    (s.map Prod.snd).sum + 1 = 2*(2*(k+1)+m) + n*(m+2) := by
  have ones (d : Nat) : ((List.replicate d (other,1)).map Prod.snd).sum = d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.add_comm]
  simp only [trap,List.length_cons,List.length_replicate,List.map_cons,List.sum_cons,ones]
  rw [Nat.add_mul,Nat.mul_add m,Nat.mul_add n,Nat.mul_comm n m]
  omega

end Pebbling.Corner

import TokenMatching

namespace Pebbling.Token.Graph

abbrev Board := Nat → Nat
def add (a b : Board) : Board := fun v => a v + b v
def unit (x : Nat) : Board := fun v => if v = x then 1 else 0
def blank : Board := fun _ => 0

variable {adj : Nat → Nat → Prop} {root : Nat}

inductive Reach (adj : Nat → Nat → Prop) : Board → Board → Prop
  | refl (a) : Reach adj a a
  | step {x y a} : adj x y →
      Reach adj (add (add (unit x) (unit x)) a) (add (unit y) a)
  | trans {a b c} : Reach adj a b → Reach adj b c → Reach adj a c

theorem swap (a b c : Board) : add a (add b c) = add b (add a c) := by
  funext v
  simp only [add]
  omega

theorem commute (a b : Board) : add a b = add b a := by
  funext i
  simp [add,Nat.add_comm]

theorem castReach {a b c d} (h : Reach adj a b) (x : c = a) (y : d = b) :
    Reach adj c d := by rw [x,y]; exact h

theorem frame {a b} (h : Reach adj a b) (c : Board) :
    Reach adj (add c a) (add c b) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ f g => exact .trans f g
  | step e => exact castReach (.step e) (swap _ _ _) (swap _ _ _)

/-- Different occurrences of the same mask can use different sources. -/
def Packet (adj : Nat → Nat → Prop) (root : Nat) (m : List Nat) (a : Board) :=
  ∀ v ∈ m, adj v root ∧ Reach adj a (unit v)

inductive Supply (adj : Nat → Nat → Prop) (root : Nat) : Masks → Board → Prop
  | nil : Supply adj root [] blank
  | cons {m ms a b} : Packet adj root m a → Supply adj root ms b →
      Supply adj root (m::ms) (add a b)

theorem permute {ms ts : Masks} (p : ms.Perm ts) {a}
    (s : Supply adj root ms a) : Supply adj root ts a := by
  induction p generalizing a with
  | nil => exact s
  | cons _ _ ih =>
    cases s with
    | cons f g => exact .cons f (ih g)
  | trans _ _ f g => exact g (f s)
  | swap =>
    cases s with
    | cons f g =>
      cases g with
      | cons h i => rw [swap]; exact .cons h (.cons f i)

def stock (r n : Nat) (l : List Nat) : Board :=
  fun v => n * unit r v + l.count v

theorem realize {ms n l a} (r : Route ms n l) (s : Supply adj root ms a) :
    Reach adj a (stock root n l) := by
  induction r generalizing a with
  | empty =>
    cases s
    apply castReach (.refl blank) rfl
    funext v
    simp [stock,blank]
  | reorder p _ ih => exact ih (permute p s)
  | @miss m ms n v vs hv _ _ ih =>
    cases s with
    | @cons _ _ b c f g =>
      refine .trans (frame (ih g) b) ?_
      rw [commute]
      refine castReach (frame (f v hv).2 (stock root n vs)) rfl ?_
      funext i
      simp only [stock,unit,List.count_cons,beq_iff_eq]
      rw [← Nat.add_assoc, show (if v = i then 1 else 0) = unit v i by
        unfold unit
        split <;> grind]
      rfl
  | @hit m ms n v x y hv _ ih =>
    cases s with
    | @cons _ _ b c f g =>
      obtain ⟨edge,path⟩ := f v hv
      refine .trans (frame (ih g) b) ?_
      rw [commute]
      refine .trans (frame path _) ?_
      apply castReach (Reach.step (a := stock root n (x ++ y)) edge) <;>
        funext i <;> simp only [stock,add,unit,List.count_cons,Nat.succ_mul,List.count_append,beq_iff_eq] <;> grind

theorem far {x m} (edges : ∀ v ∈ m, adj x v ∧ adj v root) :
    Packet adj root m (add (unit x) (unit x)) := by
  intro v hv
  obtain ⟨a,b⟩ := edges v hv
  exact ⟨b,castReach (.step (a := blank) a) (by funext i; simp [add,blank])
    (by funext i; simp [add,blank])⟩

theorem middle {v} (e : adj v root) : Packet adj root [v] (unit v) := by
  intro w h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨e,.refl _⟩

theorem quota {vs odds : List Nat} {ms : Masks} {p k : Nat} {a : Board}
    (s : Supply adj root (ms ++ odds.map (fun v => [v])) a)
    (pos : 1 ≤ p) (init : odds.Nodup) (sub : odds ⊆ vs) (inside : Inside vs ms)
    (wide : ∀ m ∈ ms, m.Nodup ∧ p+1 ≤ m.length)
    (large : vs.length + max (2*k) (4*k+1-p) < odds.length + 2*ms.length)
    (reserve : Board) :
    ∃ b, Reach adj (add reserve a) b ∧ reserve root + k < b root := by
  obtain ⟨n,l,r,h⟩ := exit_quota vs odds ms p k pos init sub inside wide large
  refine ⟨_,frame (realize r s) reserve,?_⟩
  simp [add,stock,unit]
  omega

end Pebbling.Token.Graph

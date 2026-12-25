import Obstruction

namespace Pebbling.Token.Graph.ProductRoot
open Obstruction

/-- A numbering of coordinate pairs with left inverse projections. -/
structure Code where
  tag : Nat → Nat → Nat
  x : Nat → Nat
  y : Nat → Nat
  fst : ∀ i j, x (tag i j) = i
  snd : ∀ i j, y (tag i j) = j

variable (g : Code) (A B : List Nat)
local notation "T" => g.tag

@[simp] theorem tag_eq (i j k l : Nat) : T i j = T k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa [g.fst] using congrArg g.x h, by simpa [g.snd] using congrArg g.y h⟩
  · grind

def rect := A.flatMap fun i => B.map (T i)

@[simp] theorem mem (v : Nat) : v ∈ rect g A B ↔
    ∃ i ∈ A, ∃ j ∈ B, T i j = v := by simp [rect]

@[simp] theorem size : (rect g A B).length = A.length * B.length := by
  induction A with
  | nil => simp [rect]
  | cons i A ih => simp [rect] at *; rw [ih,Nat.succ_mul,Nat.add_comm]

theorem simple (a : A.Nodup) (b : B.Nodup) : (rect g A B).Nodup := by
  have row (i : Nat) : (B.map (T i)).Nodup := by
    clear a
    induction B with
    | nil => simp
    | cons j B ih =>
      simp at b
      simp [ih b.2,b.1]
  induction A with
  | nil => simp [rect]
  | cons i A ih =>
    obtain ⟨h,u⟩ := List.nodup_cons.mp a
    change (B.map (T i) ++ rect g A B).Nodup
    refine List.nodup_append.mpr ⟨row i,ih u,?_⟩
    simp
    grind [tag_eq]

def exits := [T 1 0,T 0 1]
def mid := rect g A [0] ++ rect g [0] B
def farList := rect g [1] B ++ rect g A (1::B)
def vertices := T 0 0 :: T 1 1 :: (exits g ++ (mid g A B ++ farList g A B))

def Good (L : List Nat) := (0::1::L).Nodup

theorem distinct (a : Good A) (b : Good B) : (vertices g A B).Nodup := by
  simp [Good] at a b
  have s := simple g A [0] a.2.2 (by simp)
  have t := simple g [0] B (by simp) b.2.2
  have u := simple g [1] B (by simp) b.2.2
  have w := simple g A (1::B) a.2.2 (by simp [b])
  simp [vertices,exits,mid,farList,List.nodup_append,s,t,u,w]
  all_goals grind [tag_eq]

variable (G H : Nat → Nat → Prop)

def cart (v w : Nat) :=
  v ∈ vertices g A B ∧ w ∈ vertices g A B ∧
  ((G (g.x v) (g.x w) ∧ g.y v = g.y w) ∨
   (g.x v = g.x w ∧ H (g.y v) (g.y w)))

def mask (v : Nat) := [T (g.x v) 0,T 0 (g.y v)]

theorem order : (vertices g A B).length = (A.length+2)*(B.length+2) := by
  simp [vertices,mid,farList,exits,Nat.mul_add,Nat.add_mul]
  omega

theorem upper (a : Good A) (b : Good B)
    (left : ∀ i ∈ 1::A, G i 0) (right : ∀ j ∈ 1::B, H j 0)
    (k : Nat) (z : Board)
    (big : (A.length+2)*(B.length+2) + 4*k ≤ total (vertices g A B) (fun _ n => n) z) :
    ∃ w, Reach (cart g A B G H) z w ∧ k < w (T 0 0) := by
  have near : ∀ v ∈ exits g ++ mid g A B, cart g A B G H v (T 0 0) := by
    intro v hv
    refine ⟨by simp [vertices] at *; grind,by simp [vertices],?_⟩
    simp [exits,mid] at hv
    simp at left right
    grind [Code.fst,Code.snd]
  have coords : ∀ v ∈ T 1 1 :: farList g A B, ∃ i ∈ 1::A, ∃ j ∈ 1::B, T i j = v := by
    simp [farList]
    grind
  have paths : ∀ v ∈ T 1 1 :: farList g A B, ∀ w ∈ mask g v,
      cart g A B G H v w ∧ w ∈ exits g ++ mid g A B := by
    intro v hv w hw
    obtain ⟨i,hi,j,hj,rfl⟩ := coords v hv
    simp [mask,g.fst,g.snd] at hw
    have m : w ∈ exits g ++ mid g A B := by
      simp [exits,mid]
      grind
    refine ⟨⟨by simp [vertices] at *; grind,(near w m).1,?_⟩,m⟩
    rcases hw with rfl|rfl <;> simp [g.fst,g.snd,left i hi,right j hj]
  have width : ∀ v ∈ T 1 1 :: farList g A B, (mask g v).Nodup ∧ 1+1 ≤ (mask g v).length := by
    intro v hv
    obtain ⟨i,hi,j,hj,rfl⟩ := coords v hv
    simp [Good] at a
    simp [mask,g.fst,g.snd]
    grind
  apply upperQuota (p := 1) k (by decide) rfl (distinct g A B a b) near paths width z
  change (vertices g A B).length - 1 + max (2*k) (4*k+2-2) < total (vertices g A B) (fun _ n => n) z
  rw [← order g A B] at big
  have : 0 < (vertices g A B).length := by simp [vertices]
  omega

theorem lower (a : Good A) (b : Good B)
    (left : ∀ i, G 1 i → i = 0) (right : ∀ j, H 1 j → j = 0) (k : Nat) :
    ∃ z : Board, total (vertices g A B) (fun _ n => n) z + 1 =
      (A.length+2)*(B.length+2) + 4*k ∧ z (T 0 0) = 0 ∧
      (∀ i, i ∉ vertices g A B → z i = 0) ∧
      ∀ w, Reach (cart g A B G H) z w → w (T 0 0) ≤ k := by
  have out : ∀ w, cart g A B G H (T 1 1) w → w ∈ exits g := by
    intro w h
    obtain ⟨_,hw,e⟩ := h
    have rep : ∃ i j, T i j = w := by
      simp [vertices,exits,mid,farList] at hw
      grind
    obtain ⟨i,j,rfl⟩ := rep
    simp [g.fst,g.snd] at e
    simp [exits]
    grind
  obtain ⟨z,h,s,m,t⟩ := sharp k (distinct g A B a b)
    (fun _ _ h => ⟨h.1,h.2.1⟩) out
  refine ⟨z,?_,h,s,t⟩
  rw [← order g A B]
  unfold vertices
  rw [m]
  simp only [List.length_cons,List.length_append,show (exits g).length = 2 from rfl]
  omega

end Pebbling.Token.Graph.ProductRoot

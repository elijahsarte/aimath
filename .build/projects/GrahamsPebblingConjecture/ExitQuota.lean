import Init

namespace Pebbling.Exits

def pairs (xs : List Nat) := (xs.map (· / 2)).sum
def evenCount (xs : List Nat) := xs.length + 2*pairs xs - xs.sum

theorem rounding (xs : List Nat) : xs.sum ≤ xs.length + 2*pairs xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [pairs,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- One mask per far pair, in the original middle vertex order. -/
inductive AddAt : List Bool → List Nat → List Nat → Prop
  | here (bs xs x) : AddAt (true::bs) (x::xs) ((x+1)::xs)
  | skip (b x) {bs xs ys} : AddAt bs xs ys → AddAt (b::bs) (x::xs) (x::ys)

theorem AddAt.stats {bs xs ys} (a : AddAt bs xs ys) :
    ys.length = xs.length ∧ ys.sum = xs.sum + 1 ∧ pairs xs ≤ pairs ys := by
  induction a with
  | here => simp [pairs]; omega
  | skip =>
    simp only [pairs,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem available (bs : List Bool) (xs : List Nat) (l : bs.length = xs.length)
    (pos : 0 < bs.count true) : ∃ ys, AddAt bs xs ys := by
  induction bs generalizing xs with
  | nil => simp at pos
  | cons b bs ih =>
    cases xs with
    | nil => simp at l
    | cons x xs =>
      cases b with
      | true => exact ⟨_,.here _ _ _⟩
      | false =>
        obtain ⟨ys,a⟩ := ih xs (by simpa using l) (by simpa using pos)
        exact ⟨_,.skip _ _ a⟩

theorem improve (bs : List Bool) (xs : List Nat) (l : bs.length = xs.length)
    (few : evenCount xs < bs.count true) :
    ∃ ys, AddAt bs xs ys ∧ pairs xs < pairs ys := by
  induction bs generalizing xs with
  | nil => simp at few
  | cons b bs ih =>
    cases xs with
    | nil => simp at l
    | cons x xs =>
      by_cases good : b = true ∧ x%2 = 1
      · obtain ⟨rfl,h⟩ := good
        refine ⟨_,.here _ _ _,?_⟩
        simp only [pairs,List.map_cons,List.sum_cons]
        omega
      have small : evenCount xs < bs.count true := by
        have := rounding xs
        cases b <;> simp [evenCount,pairs] at * <;> omega
      obtain ⟨ys,a,h⟩ := ih xs (by simpa using l) small
      refine ⟨_,.skip _ _ a,?_⟩
      simp only [pairs,List.map_cons,List.sum_cons] at *
      omega

inductive Route : List (List Bool) → List Nat → List Nat → Prop
  | done (xs) : Route [] xs xs
  | step {b bs xs ys zs} : AddAt b xs ys → Route bs ys zs → Route (b::bs) xs zs

theorem greedy (p : Nat) (ms : List (List Bool)) (xs : List Nat)
    (ok : ∀ b ∈ ms, b.length = xs.length ∧ p+1 ≤ b.count true) :
    ∃ zs, Route ms xs zs ∧
      xs.sum + ms.length + min p ms.length ≤ xs.length + 2*pairs zs := by
  suffices ∀ n : Nat, n ≤ p → n ≤ evenCount xs →
      ∃ zs, Route ms xs zs ∧
        xs.sum + ms.length + min p (n+ms.length) ≤ xs.length + 2*pairs zs by
    simpa using this 0 (by omega) (by omega)
  induction ms generalizing xs with
  | nil =>
    intro n hn he
    refine ⟨_,.done xs,?_⟩
    have := rounding xs
    unfold evenCount at he
    simp only [List.length_nil]
    omega
  | cons b bs ih =>
    intro n hn he
    obtain ⟨l,c⟩ := ok b (by simp)
    have choice : ∃ ys, AddAt b xs ys ∧ min p (n+1) ≤ evenCount ys := by
      by_cases few : evenCount xs < b.count true
      · obtain ⟨ys,a,g⟩ := improve b xs l few
        refine ⟨ys,a,?_⟩
        have := a.stats
        have := rounding xs
        unfold evenCount at *
        omega
      obtain ⟨ys,a⟩ := available b xs l (by omega)
      refine ⟨ys,a,?_⟩
      have := a.stats
      unfold evenCount at *
      omega
    obtain ⟨ys,a,h⟩ := choice
    obtain ⟨len,mass,_⟩ := a.stats
    obtain ⟨zs,r,v⟩ := ih ys (fun d hd => by rw [len]; exact ok d (by simp [hd]))
      _ (Nat.min_le_left _ _) h
    refine ⟨_,.step a r,?_⟩
    rw [List.length_cons]
    omega

/-- p is one less than the guaranteed number of exits. -/
def threshold (N p k : Nat) := N + max (2*k) (4*k+1-p)

/-- Pair intersecting masks, then use odd exits for as many remaining
masks as possible. The r unused masks have disjoint, initially even exits. -/
structure Packing (xs : List Nat) (E p : Nat) where
  doubles : Nat
  singles : Nat
  unused : Nat
  partition : E = 2*doubles + singles + unused
  space : (p+1)*unused ≤ evenCount xs

def Packing.output {xs E p} (w : Packing xs E p) :=
  pairs xs + w.doubles + w.singles

theorem quota (far xs : List Nat) (ms : List (List Bool)) (t p k : Nat)
    (positive : 1 ≤ p) (size : ms.length = pairs far)
    (ok : ∀ b ∈ ms, b.length = xs.length ∧ p+1 ≤ b.count true)
    (w : Packing xs (pairs far) p)
    (large : threshold (1+far.length+xs.length) p k ≤ t+far.sum+xs.sum) :
    k+1 ≤ t+w.output ∨ ∃ zs, Route ms xs zs ∧ k+1 ≤ t+pairs zs := by
  obtain ⟨zs,r,h⟩ := greedy p ms xs ok
  by_cases win : k+1 ≤ t+w.output
  · exact Or.inl win
  refine Or.inr ⟨_,r,?_⟩
  have hf := rounding far
  have hx := rounding xs
  have part := w.partition
  have space := w.space
  unfold evenCount at space
  unfold Packing.output at win
  unfold threshold at large
  by_cases empty : w.unused = 0
  · omega
  have extra := Nat.mul_le_mul_right (w.unused-1) (show 2 ≤ p+1 by omega)
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one] at extra
  have low := Nat.mul_le_mul_left (p+1) (show 1 ≤ w.unused by omega)
  rw [Nat.mul_one] at low
  omega

end Pebbling.Exits

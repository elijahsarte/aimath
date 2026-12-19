import Init

/- OpenAI Codex. Scalar and path-cut steps for prism_four_free.md. -/
namespace Pebbling.PrismFree

/-- Opposite compression and a delivery leaving fewer than n pebbles. -/
theorem binary (n h d t extra : Nat) (mass : d+t=2*n)
    (reserve : n+h+2 ≤ d)
    (cheap : d+extra < n+(h+3)) :
    d=n+h+2 ∧ t+h+2=n ∧ extra=0 := by omega

/-- Send once through one gateway and twice through the other.
    A prescribed input from P can be charged to either gateway. -/
theorem suffix (k p a y : Nat) (regime : (k=4 ∧ p=1) ∨ (k=5 ∧ p=2))
    (charged : a+y=1) :
    p-a + (4-y) ≤ k ∧ (p+2-a) + (2-y) ≤ k := by omega

/-- One input on the suffix and two paths bypassing its interior. -/
theorem bypassBudget (k p : Nat) (regime : (k=4 ∧ p=1) ∨ (k=5 ∧ p=2)) :
    p+2=k-1 ∧ max p 2+2 ≤ k := by omega

/-- The two tokens have separate injection arcs even at coincident
    sites. A path records only the internal transit sites it needs. -/
theorem cut {α : Type} (paths : Bool → List α → Prop)
    (existsPath : ∀ i, ∃ p, paths i p)
    (bypass : ∀ i a, ∃ p, paths i p ∧ a ∉ p)
    (arcs : List Bool) (sites : List α)
    (hit : ∀ i p, paths i p → i ∈ arcs ∨ ∃ x ∈ sites, x ∈ p) :
    2 ≤ arcs.length + sites.length := by
  match arcs, sites with
  | [], [] =>
    obtain ⟨p,hp⟩ := existsPath true
    have h := hit true p hp
    simp at h
  | [], [a] =>
    obtain ⟨p,hp,ha⟩ := bypass false a
    have h := hit false p hp
    simp [ha] at h
  | [i], [] =>
    obtain ⟨p,hp⟩ := existsPath (!i)
    have h := hit (!i) p hp
    cases i <;> simp at h
  | _, _ :: _ :: _ => simp only [List.length_cons]; omega
  | _ :: _ :: _, _ => simp only [List.length_cons]; omega
  | _ :: _, _ :: _ => simp only [List.length_cons]; omega

#print axioms binary
#print axioms suffix
#print axioms bypassBudget
#print axioms cut
end Pebbling.PrismFree

import Init

/- OpenAI Codex. Two-stage counts and tight blocker incidence in four_mixed.md. -/
namespace Pebbling.FourMixed

/-- Each row records arrivals and a lost spare at a site. -/
abbrev Loads := List (Nat × Nat)

def inputs (xs : Loads) := (xs.map Prod.fst).sum
def losses (xs : Loads) := (xs.map Prod.snd).sum
def sends (xs : Loads) := (xs.map (fun x => (x.1 + 1 - x.2) / 2)).sum

theorem relay_sum (xs : Loads) :
    inputs xs ≤ 2*sends xs + losses xs := by
  induction xs with
  | nil => simp [inputs, sends, losses]
  | cons x xs ih =>
    simp only [inputs, sends, losses, List.map_cons, List.sum_cons] at *
    omega

/-- A single list can include the additional inputs carried by reverse routes.
    No restrictions on coincidences of relays or gateways enter this bound. -/
theorem two_arrivals (relays gates : Loads) (direct horizontal reverse : Nat)
    (feed : inputs relays = horizontal + reverse)
    (preserve : inputs gates = direct + sends relays)
    (fresh : losses gates = 0)
    (budget : 3 ≤ direct + (horizontal + reverse + 1 - losses relays) / 2) :
    2 ≤ sends gates := by
  have h := relay_sum relays
  have g := relay_sum gates
  omega

/-- At least one of the four remaining offers must be direct. -/
theorem four_offers (relays gates : Loads) (direct : Nat)
    (feed : inputs relays + direct = 4)
    (one : 1 ≤ direct)
    (preserve : inputs gates = direct + sends relays)
    (fresh : losses gates + losses relays = 0) :
    2 ≤ sends gates := by
  apply two_arrivals relays gates direct (inputs relays) 0 (by omega) preserve
  · omega
  · omega

/-- Two disjoint blocked routes use every available hole. -/
theorem tight_routes {α : Type} (holes : List α) (R S : α → Prop)
    (small : holes.length ≤ 2)
    (r : ∃ x ∈ holes, R x) (s : ∃ y ∈ holes, S y)
    (disjoint : ∀ x, R x → S x → False) :
    ∀ z ∈ holes, R z ∨ S z := by
  obtain ⟨x,hx,rx⟩ := r
  obtain ⟨y,hy,sy⟩ := s
  have ne : x ≠ y := by
    intro eq
    exact disjoint y (eq ▸ rx) sy
  intro z hz
  have eq : z = x ∨ z = y := by
    match holes with
    | [] => simp at hx
    | [_] =>
      simp only [List.mem_singleton] at hx hz
      exact Or.inl (hz.trans hx.symm)
    | [_,_] =>
      simp at hx hy hz
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        rcases hz with hz | hz <;> first
          | exact Or.inl (hz.trans hx.symm)
          | exact Or.inr (hz.trans hy.symm)
          | exact False.elim (ne (hx.trans hy.symm))
    | _ :: _ :: _ :: _ =>
      simp only [List.length_cons] at small
      omega
  rcases eq with h|h
  · exact Or.inl (h.symm ▸ rx)
  · exact Or.inr (h.symm ▸ sy)

#print axioms relay_sum
#print axioms two_arrivals
#print axioms four_offers
#print axioms tight_routes
end Pebbling.FourMixed

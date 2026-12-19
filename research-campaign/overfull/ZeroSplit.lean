import Init

/- OpenAI Codex. Arithmetic for saturated apex detachment at zero gap. -/
namespace Overfull.ZeroSplit

theorem balance (h r e f : Nat)
    (edges : 2*e + 2*f + h = h*h + 2*(h+r))
    (small : f ≤ r) (positive : 1 ≤ r) :
    (h+r)*(h+1) ≤ 2*e + (h+r)*r := by
  have hrr := Nat.mul_le_mul_left r positive
  simp only [Nat.mul_one] at hrr
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm r h]
  omega

theorem load (h r e used omitted : Nat)
    (room : h+1 ≤ 2*e+r)
    (cover : used+omitted+2*e = h+1) :
    used ≤ r := by
  omega

theorem parity (h r e used omitted : Nat)
    (shape : (h+r)%2 = 1) (cap : used ≤ r)
    (cover : used+omitted+2*e = h+1) :
    (r-used)%2 = omitted%2 := by omega

theorem loops (r f D odd delta slots : Nat)
    (small : f ≤ r)
    (omissions : delta+r = 2*f+D) (lost : odd ≤ delta)
    (available : 2*slots+odd = r*r+D) :
    r*(r-1) ≤ 2*slots := by
  rw [Nat.mul_sub, Nat.mul_one]
  omega

#print axioms balance
#print axioms load
#print axioms parity
#print axioms loops
end Overfull.ZeroSplit

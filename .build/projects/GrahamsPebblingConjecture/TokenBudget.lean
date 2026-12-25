import Std
namespace Pebbling.TokenBudget

theorem activation (a b m P d : Nat) (sites : b ≤ m)
    (expense : a+b+2 ≤ P+d) (cap : d ≤ m+b) :
    a+2 ≤ P + min d (m-b) + (d-(m-b))/2 := by omega

theorem star (a b m d : Nat) (three : 3 ≤ m)
    (leaves : 2*(m-1) ≤ a) (expense : a+b+2 ≤ d)
    (cap : d ≤ m+b+1) : False := by omega

theorem two_donors (a b n P d : Nat) (size : 4 ≤ n)
    (expense : a+b+2 ≤ P+d) (many : 2+b < d) :
    4 ≤ n-a + (2+P+(d-(2+b))/2) := by omega

theorem ordinary_two (a b m : Nat) (size : 6 ≤ a+m)
    (sites : b ≤ m) (disjoint : 2*(m-b) ≤ a) : 4 ≤ a+b := by omega

end Pebbling.TokenBudget
#print axioms Pebbling.TokenBudget.activation
#print axioms Pebbling.TokenBudget.star
#print axioms Pebbling.TokenBudget.two_donors
#print axioms Pebbling.TokenBudget.ordinary_two

import Rules
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace Erdos169Residues
def remN (q : ℕ) (z : ℤ) := (z % (q : ℤ)).toNat
def allowed (r : Rule) (z : ℤ) := remN r.q z ∈ r.digits
def quad (a b c : ℤ) (i : ℕ) := a+(i:ℤ)*b+((i:ℤ)*(i:ℤ))*c
def next3 (u v w : ℤ) := u-3*v+3*w
def next4 (u v w : ℤ) := 3*u-8*v+6*w

/-- Three initial residues determine the other two for any integer quadratic. -/
def ruleCheck (r : Rule) : Bool :=
  decide (0 < r.q ∧ r.q%2=1) && r.digits.all (fun a => r.digits.all (fun b =>
    r.digits.all (fun c => decide (a=b ∧ b=c) ||
      !(r.digits.contains (remN r.q (next3 a b c)) && r.digits.contains (remN r.q (next4 a b c))))))

set_option maxRecDepth 2048 in
theorem rules_checked : rules.all ruleCheck = true := by decide +kernel
#print axioms rules_checked
end Erdos169Residues

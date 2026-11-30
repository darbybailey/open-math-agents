import BlockGeometry

namespace Erdos169OriginalBlocks

/-- Pair each new row with the largest coordinate previously admitted. -/
def history (H : Nat) : List Row → List (Nat × Row)
  | [] => []
  | r :: rs => (H,r) :: history (max H r.upper) rs

def outerChecks (p : Nat × Row) : Bool :=
  decide (3*p.1+p.2.width < 3*p.2.start ∧ 4*p.1 ≤ 3*p.2.start)

set_option maxRecDepth 4096 in
theorem all_outer_checks : (history headUpper rows).all outerChecks = true := by decide +kernel

/-- One old term and four terms in the new row would force both
3d ≤ width and start ≤ old+d, incompatible with the checked bound. -/
theorem one_old_impossible (H : Nat) (r : Row) (hr : (H,r) ∈ history headUpper rows)
    (a d : Nat) (hold : a ≤ H) (hfirst : r.start ≤ a+d)
    (hlast : a+4*d ≤ r.upper) : False := by
  have h : 3*H+r.width < 3*r.start ∧ 4*H ≤ 3*r.start :=
    of_decide_eq_true (List.all_eq_true.mp all_outer_checks (H,r) hr)
  unfold Row.upper at hlast
  omega

/-- Four positive old terms and one term in the new row would force
4 times the old upper support to exceed three times the new start. -/
theorem four_old_impossible (H : Nat) (r : Row) (hr : (H,r) ∈ history headUpper rows)
    (a d : Nat) (ha : 0<a) (hold : a+3*d ≤ H)
    (hfirst : r.start ≤ a+4*d) : False := by
  have h : 3*H+r.width < 3*r.start ∧ 4*H ≤ 3*r.start :=
    of_decide_eq_true (List.all_eq_true.mp all_outer_checks (H,r) hr)
  omega

#print axioms all_outer_checks
#print axioms one_old_impossible
#print axioms four_old_impossible
end Erdos169OriginalBlocks

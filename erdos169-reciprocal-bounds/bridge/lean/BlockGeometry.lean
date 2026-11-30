import OriginalRows

namespace Erdos169OriginalBlocks

open Erdos169ProductTail

/-- Least-significant digit first; the digit in position i has weight b^i. -/
def position (b : Nat) : (d : Nat) → (Fin d → Nat) → Nat
  | 0, _ => 0
  | d+1, v => v 0 + b * position b d (fun i => v i.succ)

/-- Maximum position for the unrestricted digits 0 through M. -/
def boxWidth (b M : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => M + b * boxWidth b M d

theorem position_le (b M d : Nat) (v : Fin d → Nat) (hv : ∀ i, v i ≤ M) :
    position b d v ≤ boxWidth b M d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (hv 0) (Nat.mul_le_mul_left b (ih _ (fun i => hv i.succ)))

def Row.radix (r : Row) := 3*r.m+1+r.m%2
def Row.width (r : Row) := boxWidth r.radix (2*r.m) r.dim
def Row.upper (r : Row) := r.start+r.width
def headUpper := 1+boxWidth 5 3 62

private def verifiedRow (r : Row) : Bool :=
  decide (0 < r.start ∧ r.upper ≤ endPoint ∧
    r.width = 2*r.m*(r.radix^r.dim-1)/(r.radix-1))

set_option maxRecDepth 4096 in
theorem geometric_receipt :
    rows.length = 156 ∧ headUpper ≤ endPoint ∧ rows.all verifiedRow = true ∧
    rows.foldl (fun prev r => max prev r.upper) headUpper = endPoint := by decide +kernel

attribute [local irreducible] rows endPoint

theorem row_checks (r : Row) (hr : r ∈ rows) :
    0 < r.start ∧ r.upper ≤ endPoint ∧
      r.width = 2*r.m*(r.radix^r.dim-1)/(r.radix-1) := by
  exact of_decide_eq_true (List.all_eq_true.mp geometric_receipt.2.2.1 r hr)

theorem head_position (v : Fin 62 → Fin 4) :
    0 < 1+position 5 62 (fun i => (v i).val) ∧ 1+position 5 62 (fun i => (v i).val) ≤ endPoint := by
  constructor
  · omega
  · exact Nat.le_trans (Nat.add_le_add_left (position_le 5 3 62 _ (fun i => Nat.le_of_lt_succ (v i).isLt)) 1) geometric_receipt.2.1

theorem row_position (r : Row) (hr : r ∈ rows) (v : Fin r.dim → Fin (2*r.m+1)) :
    0 < r.start+position r.radix r.dim (fun i => (v i).val) ∧
      r.start+position r.radix r.dim (fun i => (v i).val) ≤ endPoint := by
  have checks := row_checks r hr
  constructor
  · omega
  · exact Nat.le_trans (Nat.add_le_add_left (position_le r.radix (2*r.m) _ _ (fun i => Nat.le_of_lt_succ (v i).isLt)) r.start) checks.2.1

#print axioms geometric_receipt
#print axioms row_position
end Erdos169OriginalBlocks

import BlockGeometry
import FiveTail

open Finset OMA.S_erdos_169
open Erdos169ProductTail

namespace Erdos169OriginalBlocks

abbrev Digits (r : Row) := Fin r.dim → Fin (2*r.m+1)

noncomputable def rowFiber (r : Row) (keep : Digits r → Prop) : Finset ℕ := by
  classical
  exact ((Finset.univ.filter keep).image fun v => r.start+position r.radix r.dim (fun i => (v i).val))

noncomputable def headFiber : Finset ℕ := by
  classical
  exact (Finset.univ : Finset (Fin 62 → Fin 4)).image fun v => 1+position 5 62 (fun i => (v i).val)

/-- The original mixed construction, independently allowing any predicate
on the encoded digit vectors of each of the 156 rows. -/
noncomputable def originalFiber (keep : (r : Row) → Digits r → Prop) : Finset ℕ := by
  classical
  exact headFiber ∪ rows.toFinset.biUnion (fun r => rowFiber r (keep r))

set_option maxRecDepth 1800
attribute [local irreducible] rows endPoint indices position rowFiber headFiber

theorem originalFiber_support (keep : (r : Row) → Digits r → Prop) {x : ℕ}
    (hx : x ∈ originalFiber keep) : 0 < x ∧ x ≤ endPoint := by
  classical
  unfold originalFiber at hx
  rcases Finset.mem_union.mp hx with h|h
  · unfold headFiber at h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact head_position v
  · obtain ⟨r,hr,hrx⟩ := Finset.mem_biUnion.mp h
    unfold rowFiber at hrx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hrx
    exact row_position r (List.mem_toFinset.mp hr) v

private theorem head_word (d : ℕ) (v : Fin d → Fin 4) :
    GreedyFive.Word (position 5 d (fun i => (v i).val)) := by
  induction d with
  | zero => simpa only [position] using GreedyFive.Word.zero
  | succ d ih =>
    rw [position, Nat.add_comm]
    exact GreedyFive.Word.push (ih (fun i => v i.succ)) (v 0).isLt

/-- The exact 62-digit head used in this witness is 5-AP-free. -/
theorem original_head_free : ¬ HasAP (headFiber : Set ℕ) 5 := by
  rintro ⟨a,d,hd,H⟩
  have hzero : d=0 := GreedyFive.shifted_free a d (by
    intro i hi
    have hmem : a+i*d ∈ headFiber := H i hi
    unfold headFiber at hmem
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hmem
    exact ⟨_,head_word 62 v,hv.symm.trans (Nat.add_comm 1 _)⟩)
  omega

/-- The geometric-support premise of the earlier transfer is now discharged
for all digit selections of the actual 156 input rows. -/
theorem three_input_transfer (keep : ℕ → (r : Row) → Digits r → Prop)
    (inner : ∀ j ∈ indices 8, ¬ HasAP (originalFiber (keep j) : Set ℕ) 5)
    (card : ∀ j ∈ (indices 8).erase 0, capacity ≤ (originalFiber (keep j)).card)
    (base : (787231453851504853641384102723189:ℝ)/10^32 ≤ mass (originalFiber (keep 0))) :
    ENNReal.ofReal ((787231453950053493943730358777043:ℝ)/10^32) < f 5 :=
  five_numerical_transfer (fun j => originalFiber (keep j))
    (fun j _ _ hx => originalFiber_support (keep j) hx) inner card base

#print axioms originalFiber_support
#print axioms original_head_free
#print axioms three_input_transfer
end Erdos169OriginalBlocks

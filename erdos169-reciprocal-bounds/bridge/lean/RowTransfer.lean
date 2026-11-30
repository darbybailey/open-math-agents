import Joining
namespace Erdos169OriginalBlocks
set_option maxRecDepth 2400
open Finset OMA.S_erdos_169 Erdos169ProductTail

private noncomputable def grown (keep : (r : Row) → Digits r → Prop) :
    Finset ℕ → List Row → Finset ℕ
  | A, [] => A
  | A, r::rs => grown keep (A ∪ rowFiber r (keep r)) rs

private theorem grown_eq (keep : (r : Row) → Digits r → Prop) (A : Finset ℕ) (rs : List Row) :
    grown keep A rs = A ∪ rs.toFinset.biUnion (fun r => rowFiber r (keep r)) := by
  classical
  induction rs generalizing A with
  | nil => simp [grown]
  | cons r rs ih =>
    rw [grown,ih]
    ext x
    simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert]
    aesop

attribute [local irreducible] rows ledger indices endPoint position headFiber rowFiber

private theorem grow_free (keep : (r : Row) → Digits r → Prop)
    (within : ∀ r ∈ rows, ¬ HasAP (rowFiber r (keep r) : Set ℕ) 5)
    (old : List Span) (A : Finset ℕ) (rs : List Row)
    (inputs : ∀ r ∈ rs, r ∈ rows)
    (recorded : ∀g ∈ ledger old rs, g ∈ ledger [] rows)
    (past : ∀ x ∈ A, 0<x ∧ InPast old x)
    (hA : ¬ HasAP (A : Set ℕ) 5) : ¬ HasAP (grown keep A rs : Set ℕ) 5 := by
  induction rs generalizing old A with
  | nil => exact hA
  | cons r rs ih =>
    let span : Span := ⟨r.start,r.upper⟩
    have hrow := inputs r (by simp)
    have hstep := recorded (old,r) (by rw [ledger]; exact List.mem_cons_self)
    have newIn : ∀ x∈rowFiber r (keep r), span.contains x := fun _ hx => rowFiber_span r _ hx
    have newFree := join_free old r hstep A (rowFiber r (keep r)) past newIn hA (within r hrow)
    apply ih (span::old) (A∪rowFiber r (keep r))
    · intro q hq; exact inputs q (List.mem_cons_of_mem _ hq)
    · intro g hg; apply recorded g
      rw [ledger]; exact List.mem_cons_of_mem _ hg
    · intro x hx
      rcases Finset.mem_union.mp hx with pre|added
      · obtain ⟨hp,s,hs,hin⟩ := past x pre
        refine ⟨hp,s,?_,hin⟩
        rcases List.mem_append.mp hs with initial|earlier
        · exact List.mem_append_left _ initial
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ earlier)
      · have pos := (row_checks r hrow).1
        have b := newIn x added
        exact ⟨lt_of_lt_of_le pos b.1,span,List.mem_append_right _ List.mem_cons_self,b⟩
    · exact newFree

/-- For the complete 156-stage union it suffices to prove 5-AP-freeness
within each retained row. Every cross-row progression and the head are discharged. -/
theorem originalFiber_free_of_rows (keep : (r : Row) → Digits r → Prop)
    (within : ∀ r ∈ rows, ¬ HasAP (rowFiber r (keep r) : Set ℕ) 5) :
    ¬ HasAP (originalFiber keep : Set ℕ) 5 := by
  have initial : ∀x∈headFiber, 0<x ∧ InPast [] x := by
    intro x hx
    obtain ⟨s,hs,hp⟩ := head_covered hx
    have hsupp := @originalFiber_support keep x
    have member : x ∈ originalFiber keep := Finset.mem_union_left _ hx
    exact ⟨(hsupp member).1,s,by simpa using hs,hp⟩
  have finished := grow_free keep within [] headFiber rows (fun _ h => h) (fun _ h => h) initial original_head_free
  rw [grown_eq] at finished
  exact finished

/-- Transfer with only within-row freeness, fiber counts and the initial mass left. -/
theorem rowwise_numerical_transfer (keep : ℕ → (r : Row) → Digits r → Prop)
    (within : ∀ j ∈ indices 8, ∀r∈rows, ¬ HasAP (rowFiber r (keep j r) : Set ℕ) 5)
    (card : ∀ j ∈ (indices 8).erase 0, capacity ≤ (originalFiber (keep j)).card)
    (base : (787231453851504853641384102723189:ℝ)/10^32 ≤ mass (originalFiber (keep 0))) :
    ENNReal.ofReal ((787231453950053493943730358777043:ℝ)/10^32) < f 5 :=
  three_input_transfer keep (fun j hj => originalFiber_free_of_rows (keep j) (within j hj)) card base

#print axioms originalFiber_free_of_rows
#print axioms rowwise_numerical_transfer
end Erdos169OriginalBlocks

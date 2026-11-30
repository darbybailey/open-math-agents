import MiddleSplits
import MixedFiber
namespace Erdos169OriginalBlocks
set_option maxRecDepth 2200

private theorem top_two (n : Nat) (v : Fin (n+2) → Fin 4) :
    ∃ lo hi : Fin 4,
      5^n*(5*hi.val+lo.val) ≤ position 5 (n+2) (fun i => (v i).val) ∧
      position 5 (n+2) (fun i => (v i).val) ≤ 5^n*(5*hi.val+lo.val)+boxWidth 5 3 n := by
  induction n with
  | zero =>
    refine ⟨v 0,v 1,?_⟩
    simp [position,boxWidth, Nat.add_comm]
  | succ n ih =>
    obtain ⟨lo,hi,hl,hu⟩ := ih (fun i => v i.succ)
    refine ⟨lo,hi,?_⟩
    have hd := (v 0).isLt
    rw [pow_succ',Nat.mul_assoc,boxWidth]
    change _ ≤ (v 0).val+5*position 5 (n+2) (fun i => (v i.succ).val) ∧
       (v 0).val+5*position 5 (n+2) (fun i => (v i.succ).val) ≤ _
    omega

attribute [local irreducible] position headFiber

theorem head_covered {x : ℕ} (hx : x ∈ headFiber) :
    ∃ s ∈ initialSpans, s.contains x := by
  unfold headFiber at hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨lo,hi,hl,hu⟩ := top_two 60 v
  let l := 1+5^60*(5*hi.val+lo.val)
  refine ⟨⟨l,l+boxWidth 5 3 60⟩,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨hi.val,List.mem_range.mpr hi.isLt,
        List.mem_map.mpr ⟨lo.val,List.mem_range.mpr lo.isLt,rfl⟩⟩
  · change 1+5^60*(5*hi.val+lo.val) ≤ _ ∧ _ ≤ 1+5^60*(5*hi.val+lo.val)+boxWidth 5 3 60
    exact ⟨Nat.add_le_add_left hl 1, (Nat.add_le_add_left hu 1).trans_eq (Nat.add_assoc _ _ _).symm⟩

/-- Each entry remembers all raw older boxes as well as its compression into
the shorter interval list used by the geometric checks. -/
def ledger : List Span → List Row → List (List Span × Row)
  | _, [] => []
  | old,r::rs => (old,r)::ledger (⟨r.start,r.upper⟩::old) rs

def subsumes (target source : Span) : Bool :=
  decide (target.lo ≤ source.lo ∧ source.hi ≤ target.hi)

private def compresses (g : List Span × Row) : Bool :=
  (initialSpans ++ g.1).all fun s => (cover g.1).any (fun t => subsumes t s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coverage_receipt : (ledger [] rows).all compresses = true := by decide +kernel

attribute [local irreducible] rows cover ledger
theorem prior_covered (old : List Span) (r : Row) (hr : (old,r) ∈ ledger [] rows)
    {s : Span} (hs : s ∈ initialSpans ++ old) {x : ℕ} (hx : s.contains x) :
    ∃ t ∈ cover old, t.contains x := by
  have h := List.all_eq_true.mp coverage_receipt (old,r) hr
  obtain ⟨t,ht,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp h s hs)
  have hsub : t.lo ≤ s.lo ∧ s.hi ≤ t.hi := of_decide_eq_true sub
  exact ⟨t,ht,le_trans hsub.1 hx.1,le_trans hx.2 hsub.2⟩

#print axioms head_covered
#print axioms coverage_receipt
#print axioms prior_covered
end Erdos169OriginalBlocks

import Mathlib.Tactic

namespace Erdos169Blocks

/-- Positive integers in applications; shifting the origins also allows zero here. -/
def Free5 (S : Set ℕ) : Prop :=
  ∀ a d : ℕ, (∀ i : ℕ, i < 5 → a + i * d ∈ S) → d = 0

/-- For each possible split, one of the two occupied spans is too short.
    The hypotheses use only the endpoints, so the statement applies to any block subset. -/
theorem joinBlocks {S T : Set ℕ} {old start width : ℕ}
    (hs : Free5 S) (ht : Free5 T)
    (sl : ∀ x ∈ S, 1 ≤ x ∧ x ≤ old)
    (tl : ∀ x ∈ T, start ≤ x ∧ x ≤ start + width)
    (separate : old < start)
    (s1 : width < 3 * (start - old))
    (s2 : old - 1 < start - old ∨ width < 2 * (start - old))
    (s3 : old - 1 < 2 * (start - old) ∨ width < start - old)
    (s4 : old - 1 < 3 * (start - old)) : Free5 (S ∪ T) := by
  intro a d hyp

  by_cases h4 : a + 4*d ∈ S
  · apply hs a d
    intro i hi
    rcases hyp i hi with h | h
    · exact h
    · have endS := (sl _ h4).2
      have hereT := (tl _ h).1
      have hle : i*d ≤ 4*d := Nat.mul_le_mul_right d (by omega)
      omega
  by_cases h0 : a ∈ T
  · apply ht a d
    intro i hi
    rcases hyp i hi with h | h
    · have startT := (tl _ h0).1
      have hereS := (sl _ h).2
      omega
    · exact h
  have firstS : a ∈ S := by simpa using (hyp 0 (by decide)).resolve_right (by simpa using h0)
  have lastT := (hyp 4 (by decide)).resolve_left h4
  have bounds0 := sl _ firstS
  have bounds4 := tl _ lastT
  rcases hyp 1 (by decide) with x1 | x1
  · have b1 := sl _ x1
    rcases hyp 2 (by decide) with x2 | x2
    · have b2 := sl _ x2
      rcases hyp 3 (by decide) with x3 | x3
      · have b3 := sl _ x3
        omega
      · have b3 := tl _ x3
        omega
    · have b2 := tl _ x2
      omega
  · have b1 := tl _ x1
    omega

/-- Central second difference on a five-point arithmetic progression of scalars. -/
theorem curvature (a d : ℤ) :
    a^2 + (a + 4*d)^2 - 2*(a + 2*d)^2 = 8*d^2 := by ring

#print axioms joinBlocks
#print axioms curvature
end Erdos169Blocks

import Coverage
namespace Erdos169OriginalBlocks
open Finset OMA.S_erdos_169

def oldUpper : List Span → ℕ
  | [] => headUpper
  | s::old => max (oldUpper old) s.hi

private theorem trace_history (old : List Span) (rs : List Row) :
    history (oldUpper old) rs =
      (ledger old rs).map (fun g => (oldUpper g.1,g.2)) := by
  induction rs generalizing old with
  | nil => rfl
  | cons r rs ih =>
    simp only [history, ledger, List.map_cons]
    rw [← ih]; rfl

private theorem trace_cover (old : List Span) (rs : List Row) :
    covers old rs = (ledger old rs).map (fun g => (cover g.1,g.2)) := by
  induction rs generalizing old with
  | nil => rfl
  | cons r rs ih => simp only [covers,ledger,List.map_cons,ih]

private theorem head_bounds : initialSpans.all (fun s => decide (0<s.lo ∧ s.hi ≤ headUpper)) = true := by decide +kernel

private theorem upper_head (old : List Span) : headUpper ≤ oldUpper old := by
  induction old with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_left _ _)

private theorem upper_mem {s : Span} {old : List Span} (hs : s ∈ old) : s.hi ≤ oldUpper old := by
  induction old with
  | nil => contradiction
  | cons u old ih =>
    rcases List.mem_cons.mp hs with rfl|h
    · exact le_max_right _ _
    · exact (ih h).trans (le_max_left _ _)

def InPast (old : List Span) (x : ℕ) : Prop := ∃ s ∈ initialSpans++old, s.contains x

private theorem past_le {old : List Span} {x : ℕ} (hx : InPast old x) : x ≤ oldUpper old := by
  obtain ⟨s,hs,h⟩ := hx
  apply h.2.trans
  rcases List.mem_append.mp hs with hi|hp
  · have f : 0<s.lo ∧ s.hi ≤ headUpper := of_decide_eq_true (List.all_eq_true.mp head_bounds s hi)
    exact f.2.trans (upper_head old)
  · exact upper_mem hp

theorem rowFiber_span (r : Row) (keep : Digits r → Prop) {x : ℕ} (hx : x ∈ rowFiber r keep) :
    (Span.mk r.start r.upper).contains x := by
  classical
  unfold rowFiber at hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (position_le _ _ _ _ (fun i => Nat.le_of_lt_succ (v i).isLt)) _⟩

attribute [local irreducible] rows ledger cover oldUpper headUpper

/-- Every AP that crosses from the actual previous supports into this row is impossible. -/
theorem join_free (old : List Span) (r : Row) (hr : (old,r) ∈ ledger [] rows)
    (A B : Finset ℕ) (hA : ∀x∈A, 0<x ∧ InPast old x)
    (hB : ∀x∈B, (Span.mk r.start r.upper).contains x)
    (aFree : ¬ HasAP (A : Set ℕ) 5) (bFree : ¬ HasAP (B : Set ℕ) 5) :
    ¬ HasAP ((A∪B : Finset ℕ) : Set ℕ) 5 := by
  classical
  have hh : (oldUpper old,r) ∈ history headUpper rows := by
    rw [show headUpper = oldUpper [] by rw [oldUpper], trace_history]
    exact List.mem_map.mpr ⟨(old,r),hr,rfl⟩
  have hc : (cover old,r) ∈ covers [] rows := by
    rw [trace_cover]; exact List.mem_map.mpr ⟨(old,r),hr,rfl⟩
  have hl' : 3*oldUpper old+r.width < 3*r.start ∧ 4*oldUpper old ≤ 3*r.start :=
    of_decide_eq_true (List.all_eq_true.mp all_outer_checks _ hh)
  have sep : oldUpper old < r.start := by omega
  have inCover : ∀x∈A, ∃ t ∈ cover old, t.contains x := by
    intro x hx
    obtain ⟨s,hs,mem⟩ := (hA x hx).2
    exact prior_covered old r hr hs mem
  rintro ⟨a,d,hd,H⟩
  have choice (i : ℕ) (hi : i<5) : a+i*d ∈ A ∨ a+i*d ∈ B := Finset.mem_union.mp (H i hi)
  have start := choice 0 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero] at start
  by_cases aB : a ∈ B
  · apply bFree; refine ⟨a,d,hd,?_⟩; intro i hi
    rcases choice i hi with ha|hb
    · have p := past_le (hA _ ha).2; have q : r.start ≤ a := (hB _ aB).1; omega
    · exact hb
  have aA := start.resolve_right aB
  have last := choice 4 (by decide)
  by_cases lastA : a+4*d ∈ A
  · apply aFree; refine ⟨a,d,hd,?_⟩; intro i hi
    rcases choice i hi with ha|hb
    · exact ha
    · have p := past_le (hA _ lastA).2; have q : r.start ≤ a+i*d := (hB _ hb).1
      have : i*d ≤ 4*d := Nat.mul_le_mul_right d (by omega)
      omega
  have lastB := last.resolve_left lastA
  have hu := (hB _ lastB).2
  have c1 : a+d ∈ A ∨ a+d ∈ B := by simpa only [Nat.one_mul] using choice 1 (by decide)
  rcases c1 with h1|b1
  · rcases choice 2 (by decide) with h2|b2
    · rcases choice 3 (by decide) with h3|b3
      · exact four_old_impossible _ r hh a d (hA _ aA).1 (past_le (hA _ h3).2) (hB _ lastB).1
      · obtain ⟨p,hp,ap⟩ := inCover _ aA
        obtain ⟨q,hq,aq⟩ := inCover _ h1
        obtain ⟨s,hs,as'⟩ := inCover _ h2
        exact three_old_impossible _ r hc p q s hp hq hs a d hd ap aq as' (hB _ b3).1 hu
    · obtain ⟨p,hp,ap⟩ := inCover _ aA
      obtain ⟨q,hq,aq⟩ := inCover _ h1
      exact two_old_impossible _ r hc p q hp hq a d hd ap aq (hB _ b2).1 hu
  · exact one_old_impossible _ r hh a d (past_le (hA _ aA).2) (hB _ b1).1 hu

#print axioms join_free
end Erdos169OriginalBlocks

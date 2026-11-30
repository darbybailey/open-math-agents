import OuterSplits
namespace Erdos169OriginalBlocks

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Span.contains (p : Span) (n : Nat) := p.lo ≤ n ∧ n ≤ p.hi

def initialSpans : List Span :=
  (List.range 4).flatMap fun hi => (List.range 4).map fun lo =>
    let l := 1+5^60*(5*hi+lo)
    ⟨l,l+boxWidth 5 3 60⟩

/-- From the sixth row onward, collapse the distant past to its right endpoint. -/
def cover (recent : List Span) : List Span :=
  match recent with
  | a::b::c::d::e::_ => [⟨1,e.hi⟩,d,c,b,a]
  | _ => initialSpans ++ recent.reverse

def covers : List Span → List Row → List (List Span × Row)
  | _, [] => []
  | hist,r::rs => (cover hist,r)::covers (⟨r.start,r.upper⟩::hist) rs

private def checkTwo (L w : Nat) (p q : Span) : Bool :=
  let maxD := min (w/2) (q.hi-p.lo)
  decide (q.hi < p.lo ∨ maxD < max 1 (q.lo-p.hi) ∨
      p.hi+2*maxD < L ∨ q.hi+maxD < L)

private def checkThree (L w : Nat) (p q s : Span) : Bool :=
  let maxD := min w (min (q.hi-p.lo) (min ((s.hi-p.lo)/2) (s.hi-q.lo)))
  let minD := max 1 (max (q.lo-p.hi) (max ((s.lo-p.hi+1)/2) (s.lo-q.hi)))
  decide (q.hi < p.lo ∨ s.hi < q.lo ∨ maxD < minD ∨
    p.hi+3*maxD < L ∨ q.hi+2*maxD < L ∨ s.hi+maxD < L)

private theorem two_sound (L w a d : Nat) (p q : Span) (hd : 0<d)
    (hc : checkTwo L w p q = true) (hp : p.contains a) (hq : q.contains (a+d))
    (hl : L ≤ a+2*d) (hu : a+4*d ≤ L+w) : False := by
  unfold Span.contains at hp hq
  have h := of_decide_eq_true hc
  change q.hi < p.lo ∨ min (w/2) (q.hi-p.lo) < max 1 (q.lo-p.hi) ∨ _ at h
  have u : d ≤ min (w/2) (q.hi-p.lo) := Nat.le_min.mpr ⟨by omega,by omega⟩
  have l : max 1 (q.lo-p.hi) ≤ d := Nat.max_le.mpr ⟨by omega,by omega⟩
  rcases h with h|h|h|h <;> omega

private theorem three_sound (L w a d : Nat) (p q s : Span) (hd : 0<d)
    (hc : checkThree L w p q s = true) (hp : p.contains a) (hq : q.contains (a+d))
    (hs : s.contains (a+2*d)) (hl : L ≤ a+3*d) (hu : a+4*d ≤ L+w) : False := by
  unfold Span.contains at hp hq hs
  let upper := min w (min (q.hi-p.lo) (min ((s.hi-p.lo)/2) (s.hi-q.lo)))
  let lower := max 1 (max (q.lo-p.hi) (max ((s.lo-p.hi+1)/2) (s.lo-q.hi)))
  have h : q.hi < p.lo ∨ s.hi < q.lo ∨ upper < lower ∨
      p.hi+3*upper < L ∨ q.hi+2*upper < L ∨ s.hi+upper < L := of_decide_eq_true hc
  have u : d ≤ upper := by
    simp only [upper,Nat.le_min]; exact ⟨by omega,by omega,by omega,by omega⟩
  have l : lower ≤ d := by
    simp only [lower,Nat.max_le]; exact ⟨by omega,by omega,by omega,by omega⟩
  rcases h with h|h|h|h|h|h <;> omega

private def groupChecks (g : List Span × Row) : Bool :=
  let spans := g.1
  let L := g.2.start
  let w := g.2.width
  spans.all fun p => spans.all fun q =>
    checkTwo L w p q && (spans.all fun s => checkThree L w p q s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem middle_receipt : (covers [] rows).all groupChecks = true := by decide +kernel

attribute [local irreducible] rows groupChecks covers

theorem two_old_impossible (S : List Span) (r : Row) (hr : (S,r) ∈ covers [] rows)
    (p q : Span) (hp : p∈S) (hq : q∈S) (a d : Nat) (hd : 0<d)
    (ha : p.contains a) (hb : q.contains (a+d)) (hl : r.start ≤ a+2*d)
    (hu : a+4*d ≤ r.upper) : False := by
  have h := List.all_eq_true.mp middle_receipt (S,r) hr
  unfold groupChecks at h
  exact two_sound _ _ a d p q hd (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)).1 ha hb hl hu

theorem three_old_impossible (S : List Span) (r : Row) (hr : (S,r) ∈ covers [] rows)
    (p q s : Span) (hp : p∈S) (hq : q∈S) (hs : s∈S) (a d : Nat) (hd : 0<d)
    (ha : p.contains a) (hb : q.contains (a+d)) (hc : s.contains (a+2*d))
    (hl : r.start ≤ a+3*d) (hu : a+4*d ≤ r.upper) : False := by
  have h := List.all_eq_true.mp middle_receipt (S,r) hr
  unfold groupChecks at h
  have h' := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)).2
  exact three_sound _ _ a d p q s hd (List.all_eq_true.mp h' s hs) ha hb hc hl hu

#print axioms middle_receipt
#print axioms two_old_impossible
#print axioms three_old_impossible
end Erdos169OriginalBlocks

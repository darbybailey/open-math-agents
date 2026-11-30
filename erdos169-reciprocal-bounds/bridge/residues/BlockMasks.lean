import Masks
import QuadraticResidues

namespace Erdos169Residues

def decode (q : ℕ) : Rule := (rules.find? (fun r => r.q == q)).getD ⟨0,[]⟩
def Stage.filters (s : Stage) := s.radices.map decode

private def highCheck (digits : List ℤ) : Bool :=
  digits.all fun p => digits.all fun q => digits.all fun r =>
    let sec := r-2*q+p
    let third := p-3*q+3*r
    let fourth := q-3*r+3*third
    decide (sec ≤ 0 ∨ sec%2 ≠ 0 ∨ (q-p-sec/2)%2 ≠ 0 ∨ third ∉ digits ∨ fourth ∉ digits)

private def rowCheck (s : Stage) : Bool :=
  s.radices.all (fun q => decide (decode q ∈ rules ∧ (decode q).q=q)) &&
  decide (0<modulus s.filters ∧ modulus s.filters%2=1) && highCheck s.high

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem masks_checked : witnessRows.length=156 ∧ witnessRows.map Stage.radices=stages ∧
    witnessRows.all rowCheck=true := by decide +kernel

private theorem high_rule (D : List ℤ) (ok : highCheck D=true) (a b c : ℤ)
    (hb : b%2=0) (hc : 0<c) (H : ∀ i<5, quad a b c i ∈ D) : False := by
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok _ (H 0 (by decide))) _ (H 1 (by decide))) _ (H 2 (by decide)))
  have h3 := H 3 (by decide)
  have h4 := H 4 (by decide)
  have p2 : quad a b c 2-2*quad a b c 1+quad a b c 0 = 2*c := by unfold quad; norm_num; ring
  have p3 : quad a b c 0-3*quad a b c 1+3*quad a b c 2 = quad a b c 3 := by unfold quad; norm_num; ring
  have p4 : quad a b c 1-3*quad a b c 2+3*quad a b c 3 = quad a b c 4 := by unfold quad; norm_num; ring
  have slope : quad a b c 1-quad a b c 0-c=b := by unfold quad; norm_num; ring
  rw [p2,p3,p4] at h
  rcases h with u|u|u|u|u
  · omega
  · omega
  · have eq : (2*c)/2=c := by omega
    rw [eq,slope,hb] at u; contradiction
  · exact u h3
  · exact u h4

private theorem checked_filters (s : Stage) (h : s∈witnessRows) :
    (∀r∈s.filters, r∈rules) ∧ 0<modulus s.filters ∧ modulus s.filters%2=1 ∧ highCheck s.high=true := by
  obtain ⟨hlo,hhi⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp masks_checked.2.2 s h)
  obtain ⟨hr,hM⟩ := Bool.and_eq_true_iff.mp hlo
  have facts : 0<modulus s.filters ∧ modulus s.filters%2=1 := of_decide_eq_true hM
  refine ⟨?_,facts.1,facts.2,hhi⟩
  intro r hmem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmem
  exact (of_decide_eq_true (List.all_eq_true.mp hr q hq) :
    decode q∈rules ∧ (decode q).q=q).1

/-- The actual low digit list plus the actual high quotient mask excludes each
positive-curvature integer quadratic with even linear coefficient. The
cyclic low-digit filter may have any shift. -/
theorem witness_row_forbids_quadratic (s : Stage) (hs : s∈witnessRows)
    (a b c shift : ℤ) (evenB : b%2=0) (positiveC : 0<c)
    (low : ∀ i<5, accepted s.filters (quad a b c i-shift))
    (high : ∀ i<5, (quad a b c i+s.offset)/modulus s.filters ∈ s.high) : False := by
  obtain ⟨used,pos,odd,check⟩ := checked_filters s hs
  let M := modulus s.filters
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := shifted_mixed_rule s.filters used a b c shift low
  change b=M*v at hv
  change c=M*w at hw
  have hwPos : 0<w := by
    by_contra! hn
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt pos) hn
    exact (not_le_of_gt positiveC) (hw ▸ nonpos)
  have hodd : M%2=1 := odd
  have hvEven : v%2=0 := by
    rw [hv,Int.mul_emod,hodd] at evenB
    simpa using evenB
  apply high_rule s.high check ((a+s.offset)/M) v w hvEven hwPos
  intro i hi
  have h := high i hi
  have eq : quad a b c i+s.offset = a+s.offset+((i:ℤ)*v+((i:ℤ)*i)*w)*M := by
    rw [hv,hw]; unfold quad; ring
  change (quad a b c i+s.offset)/M ∈ s.high at h
  rw [eq,Int.add_mul_ediv_right _ _ (ne_of_gt pos)] at h
  simpa only [quad,add_assoc] using h

#print axioms masks_checked
#print axioms witness_row_forbids_quadratic
end Erdos169Residues

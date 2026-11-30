import CheckCoefficients
namespace Erdos169Residues

private theorem rem_cast {q : ℕ} (hq : 0<q) (z : ℤ) :
    ((remN q z : ℕ) : ℤ) = z%q := by
  unfold remN
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hq))

private theorem rem_mod {q : ℕ} (hq : 0<q) (z : ℤ) : (remN q z : ℤ) ≡ z [ZMOD (q:ℤ)] := by
  rw [rem_cast hq]; exact Int.mod_modEq _ _

private theorem equal_coeffs (q a b c : ℤ) (odd : q%2=1)
    (eq1 : quad a b c 0 ≡ quad a b c 1 [ZMOD q])
    (eq2 : quad a b c 0 ≡ quad a b c 2 [ZMOD q]) :
    q ∣ b ∧ q ∣ c := by
  have h1 : q ∣ b+c := by
    convert eq1.dvd using 1; unfold quad; norm_num; ring
  have h2 : q ∣ 2*b+4*c := by
    convert eq2.dvd using 1; unfold quad; norm_num; ring
  have twice : q ∣ 2*c := by
    have hdiff := dvd_sub h2 (dvd_mul_of_dvd_right h1 2)
    rwa [show 2*b+4*c-2*(b+c)=2*c by ring] at hdiff
  obtain ⟨z,hz⟩ := twice
  have hc : q ∣ c := by
    use c-(q/2)*z
    have hq : q-2*(q/2)=1 := by omega
    calc c = (q-2*(q/2))*c := by rw [hq,one_mul]
         _ = q*c-(q/2)*(2*c) := by ring
         _ = q*(c-(q/2)*z) := by rw [hz]; ring
  exact ⟨by simpa only [add_sub_cancel_right] using dvd_sub h1 hc,hc⟩

/-- Five consecutive allowed residues force the radix to divide both
nonconstant coefficients of the integer quadratic. -/
theorem single_rule {r : Rule} (hr : r∈rules) (a b c : ℤ)
    (H : ∀ i<5, allowed r (quad a b c i)) : (r.q:ℤ) ∣ b ∧ (r.q:ℤ) ∣ c := by
  have check := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules_checked r hr)
  have facts : 0<r.q ∧ r.q%2=1 := of_decide_eq_true check.1
  let y := quad a b c
  let d (i : ℕ) := remN r.q (y i)
  have tr (i : ℕ) : (d i:ℤ) ≡ y i [ZMOD (r.q:ℤ)] := rem_mod facts.1 _
  have g3 : next3 (y 0) (y 1) (y 2) = y 3 := by dsimp [next3,y,quad]; ring
  have g4 : next4 (y 0) (y 1) (y 2) = y 4 := by dsimp [next4,y,quad]; ring
  have e3 : next3 (d 0) (d 1) (d 2) ≡ y 3 [ZMOD (r.q:ℤ)] := by
    rw [← g3]; exact ((tr 0).sub ((tr 1).mul_left 3)).add ((tr 2).mul_left 3)
  have e4 : next4 (d 0) (d 1) (d 2) ≡ y 4 [ZMOD (r.q:ℤ)] := by
    rw [← g4]; exact (((tr 0).mul_left 3).sub ((tr 1).mul_left 8)).add ((tr 2).mul_left 6)
  have m3 : remN r.q (next3 (d 0) (d 1) (d 2)) ∈ r.digits := by
    rw [show remN r.q (next3 (d 0) (d 1) (d 2))=d 3 from congrArg Int.toNat e3.eq]; exact H 3 (by decide)
  have m4 : remN r.q (next4 (d 0) (d 1) (d 2)) ∈ r.digits := by
    rw [show remN r.q (next4 (d 0) (d 1) (d 2))=d 4 from congrArg Int.toNat e4.eq]; exact H 4 (by decide)
  have h := Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check.2 (d 0) (H 0 (by decide))) (d 1) (H 1 (by decide))) (d 2) (H 2 (by decide)))
  have eqs : d 0=d 1 ∧ d 1=d 2 := by
    rcases h with yes|no
    · exact of_decide_eq_true yes
    · simp at no
      exact (no.elim (fun w => w m3) (fun w => w m4)).elim
  have lift (i j : ℕ) (hij : d i=d j) : y i ≡ y j [ZMOD (r.q:ℤ)] :=
    (tr i).symm.trans (hij ▸ tr j)
  exact equal_coeffs _ _ _ _ (by exact_mod_cast facts.2) (lift 0 1 eqs.1) (lift 0 2 (eqs.1.trans eqs.2))

/-- Least-significant mixed digit first; unrestricted higher digits are
ignored once the recorded radix list is exhausted. -/
def accepted : List Rule → ℤ → Prop
  | [], _ => True
  | r::rs, x => allowed r x ∧ accepted rs (x/(r.q:ℤ))

def modulus : List Rule → ℤ
  | [] => 1
  | r::rs => r.q*modulus rs

theorem mixed_rule (rs : List Rule) (used : ∀r∈rs, r∈rules) (a b c : ℤ)
    (H : ∀ i<5, accepted rs (quad a b c i)) : modulus rs ∣ b ∧ modulus rs ∣ c := by
  induction rs generalizing a b c with
  | nil => exact ⟨one_dvd _,one_dvd _⟩
  | cons r rs ih =>
    have hr := used r List.mem_cons_self
    have hp : 0<r.q := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules_checked r hr)).1 : 0<r.q ∧ r.q%2=1).1
    have hq : (r.q:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    obtain ⟨⟨b',hb⟩,⟨c',hc⟩⟩ := single_rule hr a b c (fun i hi => (H i hi).1)
    have next (i : ℕ) (hi : i<5) : accepted rs (quad (a/r.q) b' c' i) := by
      have h := (H i hi).2
      have eq : quad a b c i = a+((i:ℤ)*b'+((i:ℤ)*i)*c')*r.q := by rw [hb,hc]; unfold quad; ring
      rw [eq,Int.add_mul_ediv_right _ _ hq] at h
      simpa only [quad,add_assoc] using h
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := ih (fun z hz => used z (List.mem_cons_of_mem _ hz)) _ _ _ next
    exact ⟨⟨s,by rw [hb,hs]; simp [modulus,mul_assoc]⟩,⟨t,by rw [hc,ht]; simp [modulus,mul_assoc]⟩⟩

/-- Translate the whole cyclic filter by any fixed integer without changing
the conclusions on the linear and quadratic coefficients. -/
theorem shifted_mixed_rule (rs : List Rule) (used : ∀r∈rs, r∈rules) (a b c shift : ℤ)
    (H : ∀ i<5, accepted rs (quad a b c i-shift)) : modulus rs ∣ b ∧ modulus rs ∣ c := by
  apply mixed_rule rs used (a-shift) b c
  intro i hi
  rw [show quad (a-shift) b c i = quad a b c i-shift by unfold quad; ring]
  exact H i hi

#print axioms single_rule
#print axioms shifted_mixed_rule
end Erdos169Residues

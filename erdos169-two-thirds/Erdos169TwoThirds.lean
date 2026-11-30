import OMAStatements.S_erdos_169

namespace F169.Radix

/-- A progression with positive natural common difference, as in the board statement. -/
abbrev PositiveAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ A

def words (b : ℕ) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => ((words b D n) ×ˢ D).image (fun p => b * p.1 + p.2)

private def SignedFree (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a t : ℤ, (∀ i < k, ∃ x ∈ S, (x : ℤ) = a + (i : ℤ) * t) → t = 0

private theorem free_of_signed {S : Finset ℕ} {k : ℕ} (hs : SignedFree S k) :
    ¬ PositiveAP (S : Set ℕ) k := by
  rintro ⟨a,t,ht,H⟩
  have hz := hs (a : ℤ) (t : ℤ) (fun i hi => ⟨a+i*t,H i hi,by push_cast; ring⟩)
  omega

private theorem signed_of_free {S : Finset ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hs : ¬ PositiveAP (S : Set ℕ) k) : SignedFree S k := by
  have inc (a t : ℤ) (ht : 0 < t)
      (h : ∀ i < k, ∃ x ∈ S, (x : ℤ) = a + (i : ℤ) * t) : False := by
    obtain ⟨x,hx,ex⟩ := h 0 (by omega)
    simp at ex
    have ea : 0 ≤ a := by omega
    apply hs
    refine ⟨a.toNat,t.toNat, by omega, ?_⟩
    intro i hi
    obtain ⟨y,hy,ey⟩ := h i hi
    have eq : (a.toNat + i*t.toNat : ℕ) = y := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg ea, Int.toNat_of_nonneg (le_of_lt ht)]
      exact ey.symm
    rw [eq]
    exact hy
  intro a t H
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply inc (a + (((k-1 : ℕ) : ℤ))*t) (-t) (by omega)
    intro i hi
    obtain ⟨x,hx,ex⟩ := H (k-1-i) (by omega)
    refine ⟨x,hx,ex.trans ?_⟩
    rw [Nat.cast_sub (by omega : i ≤ k-1)]
    ring
  · exact inc a t hpos H

/-- Integer multiples of the radix with magnitude strictly below it vanish. -/
private theorem no_carry {b z v : ℤ} (hb : 0 < b)
    (hz : -b < z ∧ z < b) (hv : z = b*v) : z = 0 := by
  rcases lt_trichotomy v 0 with h | h | h
  · have h' : v ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left h' (le_of_lt hb)
    omega
  · simp [hv,h]
  · have h' : 1 ≤ v := by omega
    have := mul_le_mul_of_nonneg_left h' (le_of_lt hb)
    omega

/-- Tensoring AP-free sets with a carry-free low digit preserves AP-freedom. -/
theorem step_free {b N k : ℕ} {S D : Finset ℕ}
    (hk : 2 ≤ k) (hb : 0 < b) (hsize : 2*N ≤ b) (hD : ∀ d ∈ D, d < N)
    (hs : ¬ PositiveAP (S : Set ℕ) k) (hd : ¬ PositiveAP (D : Set ℕ) k) :
    ¬ PositiveAP ((((S ×ˢ D).image (fun p => b*p.1+p.2) : Finset ℕ) : Set ℕ)) k := by
  apply free_of_signed
  intro a t H
  have ext (i : ℕ) (hi : i < k) : ∃ s ∈ S, ∃ d ∈ D,
      (b : ℤ) * s + d = a + (i : ℤ)*t := by
    obtain ⟨_,hz,eq⟩ := H i hi
    rcases Finset.mem_image.mp hz with ⟨⟨s,d⟩,hp,rfl⟩
    obtain ⟨hsd,hdd⟩ := Finset.mem_product.mp hp
    exact ⟨s,hsd,d,hdd,by push_cast at eq; exact eq⟩
  classical
  have choices (i : Fin k) := ext i i.isLt
  choose y hy x hx eq using choices
  let X (i : ℕ) : ℤ := if h : i < k then (x ⟨i,h⟩ : ℕ) else 0
  let Y (i : ℕ) : ℤ := if h : i < k then (y ⟨i,h⟩ : ℕ) else 0
  have allEq (i : ℕ) (hi : i < k) : (b : ℤ)*Y i + X i = a + (i:ℤ)*t := by
    simpa [X,Y,hi] using eq ⟨i,hi⟩
  have bounds (i : ℕ) (hi : i < k) : 0 ≤ X i ∧ X i < (N:ℤ) := by
    have := hD _ (hx ⟨i,hi⟩)
    simp only [X, dif_pos hi]
    omega
  let u := X 1 - X 0
  let v := Y 1 - Y 0
  have e0 := allEq 0 (by omega)
  have e1 := allEq 1 (by omega)
  simp at e0 e1
  have tEq : t = b*v + u := by dsimp [v,u]; linarith [e0,e1]
  have du (i : ℕ) (hi : i+1 < k) : X (i+1) - X i = u := by
    have ei := allEq i (by omega)
    have ej := allEq (i+1) hi
    push_cast at ej
    let z := X (i+1) - X i - u
    have hdiv : z = (b:ℤ) * (v-(Y (i+1)-Y i)) := by dsimp [z]; linarith [ei,ej,tEq]
    have hsmall : -(b:ℤ) < z ∧ z < (b:ℤ) := by
      dsimp [z,u]
      have b0 := bounds 0 (by omega)
      have b1 := bounds 1 (by omega)
      have bi := bounds i (by omega)
      have bj := bounds (i+1) hi
      omega
    have := no_carry (by exact_mod_cast hb) hsmall hdiv
    dsimp [z] at this
    omega
  have xlin (i : ℕ) (hi : i < k) : X i = X 0 + (i:ℤ)*u := by
    induction i with
    | zero => simp
    | succ j IH =>
      have hprev := IH (by omega)
      have hnext := du j hi
      push_cast
      linarith
  have hu := signed_of_free hk hd (X 0) u (fun i hi => ⟨x ⟨i,hi⟩,hx ⟨i,hi⟩, by simpa [X,hi] using xlin i hi⟩)
  have ylin (i : ℕ) (hi : i < k) : Y i = Y 0 + (i:ℤ)*v := by
    have ei := allEq i hi
    have ex := xlin i hi
    have hprod : (b:ℤ) * Y i = b * (Y 0 + (i:ℤ)*v) := by
      rw [tEq] at ei
      linear_combination ei - e0 - ex
    exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hb) hprod
  have hv := signed_of_free hk hs (Y 0) v (fun i hi => ⟨y ⟨i,hi⟩,hy ⟨i,hi⟩, by simpa [Y,hi] using ylin i hi⟩)
  simp [hu,hv] at tEq
  exact tEq

theorem words_free {b N k : ℕ} {D : Finset ℕ} (hk : 2 ≤ k) (hb : 0 < b)
    (hsize : 2*N ≤ b) (hD : ∀ d ∈ D, d < N) (hd : ¬ PositiveAP (D : Set ℕ) k) (n : ℕ) :
    ¬ PositiveAP ((words b D n : Finset ℕ) : Set ℕ) k := by
  induction n with
  | zero =>
    rintro ⟨a,t,ht,H⟩
    have e0 := H 0 (by omega)
    have e1 := H 1 (by omega)
    simp [words] at e0 e1
    omega
  | succ n ih => exact step_free hk hb hsize hD ih hd

#print axioms words_free
end F169.Radix

namespace F169.Radix

/-- The mass of nonzero radix words, shifted by one to positive denominators. -/
noncomputable def coeff (q : ℕ) : ℝ := if q = 0 then 0 else 1 / (q + 1 : ℝ)
noncomputable def weight (S : Finset ℕ) : ℝ := ∑ q ∈ S, coeff q

theorem layer {b : ℕ} {S D : Finset ℕ} (hb : 0 < b)
    (hs : 0 ∈ S) (hd : ∀ d ∈ D, d < b) :
    weight D + ((D.card : ℝ) / b) * weight S ≤
      weight ((S ×ˢ D).image (fun p => b * p.1 + p.2)) := by
  classical
  have inj : Set.InjOn (fun p : ℕ × ℕ => b*p.1+p.2) (↑(S ×ˢ D) : Set (ℕ × ℕ)) := by
    rintro ⟨x,d⟩ h ⟨y,e⟩ hh he
    have hd' := hd d (Finset.mem_product.mp h).2
    have he' := hd e (Finset.mem_product.mp hh).2
    change b*x+d=b*y+e at he
    have eqd := congrArg (· % b) he
    simp [Nat.mod_eq_of_lt hd', Nat.mod_eq_of_lt he'] at eqd
    have eqx : x=y := Nat.eq_of_mul_eq_mul_left hb (by omega)
    exact Prod.ext eqx eqd
  have hr (q : ℕ) : (if q = 0 then weight D else 0) + (D.card : ℝ)/b * coeff q
       ≤ ∑ d ∈ D, coeff (b*q+d) := by
    by_cases hq : q = 0
    · simp [hq, coeff, weight]
    · have basepos : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [if_neg hq, zero_add]
      calc
        _ = ∑ _d ∈ D, (1 / (b : ℝ)) * coeff q := by simp; ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro d hmem
          have nonzero : b*q+d ≠ 0 := by have := Nat.mul_pos hb (Nat.pos_of_ne_zero hq); omega
          have bound : (b*q+d+1 : ℕ) ≤ b*(q+1) := by
            rw [Nat.mul_add]; have := hd d hmem; omega
          rw [coeff, if_neg hq, coeff, if_neg nonzero]
          push_cast
          rw [one_div_mul_one_div]
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast bound
  unfold weight
  rw [Finset.sum_image inj, Finset.sum_product]
  calc
    _ = ∑ q ∈ S, ((if q = 0 then weight D else 0) + (D.card : ℝ)/b * coeff q) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [hs, weight]
    _ ≤ _ := Finset.sum_le_sum (fun q _ => hr q)

/-- A bounded sequence cannot gain by a fixed positive amount at every step. -/
theorem bounded_recurrence {u : ℕ → ℝ} {a r B : ℝ} (hr : r ≤ 1)
    (upper : ∀ n, u n ≤ B) (step : ∀ n, a + r * u n ≤ u (n+1)) : a ≤ (1-r)*B := by
  by_contra! neg
  let e := a-(1-r)*B
  have he : 0 < e := by dsimp [e]; linarith
  have inc (n : ℕ) : u n+e ≤ u (n+1) := by
    have hx := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (upper n))
    dsimp [e]; nlinarith [step n]
  have grow (n : ℕ) : u 0 + (n : ℝ)*e ≤ u n := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [inc n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((B-u 0)/e)
  have h := (div_lt_iff₀ he).mp hn
  linarith [grow n,upper n]

#print axioms layer
#print axioms bounded_recurrence
end F169.Radix

namespace F169.Radix

open OMA.S_erdos_169

theorem words_zero {D : Finset ℕ} (h : 0 ∈ D) (b n : ℕ) : 0 ∈ words b D n := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact Finset.mem_image.mpr ⟨(0,0), Finset.mem_product.mpr ⟨ih,h⟩, by simp⟩

/-- Pass from a finite word set on zero-based indices to its positive translate. -/
theorem bounded_weight {S : Finset ℕ} {k : ℕ} (hk : 0 < k) (h0 : 0 ∈ S)
    (free : ¬ HasAP (S : Set ℕ) k) (hfin : f k ≠ ⊤) : weight S ≤ (f k).toReal - 1 := by
  classical
  let P := S.image (· + 1)
  have pos (n : ℕ) (hn : n ∈ P) : 0 < n := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
    omega
  have safe : ¬ HasAP (P : Set ℕ) k := by
    rintro ⟨a,d,hd,H⟩
    have ha : 0 < a := pos a (by simpa using H 0 hk)
    apply free
    refine ⟨a-1,d,hd,?_⟩
    intro i hi
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (H i hi)
    change z+1=a+i*d at e
    have eq : a-1+i*d=z := by omega
    simpa [eq] using hz
  have hmass : (∑ n ∈ P, (1:ENNReal)/n) ≤ f k := by
    have hh : (∑' n : (P : Set ℕ), (1:ENNReal)/(n:ℕ)) ≤ f k :=
      le_iSup_of_le (P : Set ℕ) (le_iSup_of_le ⟨pos,safe⟩ le_rfl)
    rw [tsum_fintype] at hh
    exact (Finset.sum_finset_coe (fun n : ℕ => (1:ENNReal)/n) P).symm.le.trans hh
  have bound : (∑ n ∈ P, (1:ℝ)/n) ≤ (f k).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine le_trans (Finset.sum_le_sum ?_) hmass
    intro i hi
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (pos i hi))]
    simp
  have parts (n : ℕ) : (1:ℝ)/((n:ℝ)+1) = (if n=0 then 1 else 0) + coeff n := by
    by_cases h : n=0 <;> simp [h,coeff]
  dsimp only [P] at bound
  rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)] at bound
  simp only [Nat.cast_add, Nat.cast_one, parts, Finset.sum_add_distrib] at bound
  simpa [weight,h0] using (le_sub_iff_add_le.mpr (by simpa [add_comm,h0] using bound) :
    (∑ n ∈ S, coeff n) ≤ (f k).toReal - 1)

theorem color_amp {N k : ℕ} (hk : 3 ≤ k) (hN : 0 < N) (hfin : f k ≠ ⊤)
    (C : Finset ℕ) (hc : C.Nonempty) (hr : C ⊆ Finset.Icc 1 N)
    (hf : ¬ HasAP (C : Set ℕ) k) :
    (∑ n ∈ C, 1 / (n : ℝ)) ≤ (1 - (C.card : ℝ) / ((2*N : ℕ) : ℝ)) *
      ((f k).toReal - 1) + 1 / ((C.min' hc : ℕ) : ℝ) := by
  classical
  let m := C.min' hc
  let D := C.image (fun n => n-m)
  let b := 2*N
  have hm : m ∈ C := C.min'_mem hc
  have mpos : 1 ≤ m := (Finset.mem_Icc.mp (hr hm)).1
  have mmin (n : ℕ) (hn : n ∈ C) : m ≤ n := C.min'_le n hn
  have inj : Set.InjOn (fun n : ℕ => n-m) (C : Set ℕ) := by
    intro x hx y hy h
    change x-m=y-m at h
    have xx := mmin x hx; have yy := mmin y hy; omega
  have ccard : D.card = C.card := Finset.card_image_of_injOn inj
  have zeroD : 0 ∈ D := Finset.mem_image.mpr ⟨m, hm, Nat.sub_self m⟩
  have small (d : ℕ) (hd : d ∈ D) : d < N := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hd
    have := (Finset.mem_Icc.mp (hr hn)).2
    omega
  have dfree : ¬ HasAP (D : Set ℕ) k := by
    rintro ⟨a,t,ht,H⟩; apply hf
    refine ⟨m+a,t,ht,?_⟩
    intro i hi
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (H i hi)
    change z-m=a+i*t at eq
    have := mmin z hz
    have e : m+a+i*t=z := by omega
    simpa [e] using hz
  have bpos : 0 < b := by dsimp [b]; omega
  have db (d : ℕ) (hd : d ∈ D) : d < b := by have := small d hd; dsimp [b]; omega
  have cmax : D.card ≤ b := le_trans (Finset.card_le_card (show D ⊆ Finset.range b from
    fun d hd => Finset.mem_range.mpr (db d hd))) (by simp)
  have step (n : ℕ) := layer bpos (words_zero zeroD b n) db
  have lim := bounded_recurrence (u:=fun n => weight (words b D n))
    (r:=(D.card:ℝ)/b) (a:=weight D) (B:=(f k).toReal-1)
    ((div_le_one (by exact_mod_cast bpos)).mpr (by exact_mod_cast cmax))
    (fun n => bounded_weight (by omega : 0<k) (words_zero zeroD b n)
       (words_free (N:=N) (by omega) bpos (by rfl) small dfree n) hfin)
    (fun n => step n)
  have hs : (∑ n ∈ C, 1 / (n : ℝ)) ≤ weight D + 1 / (m : ℝ) := by
    have point (n : ℕ) (hn : n ∈ C) : 1 / (n : ℝ) ≤ coeff (n-m) + (if n=m then 1/(m:ℝ) else 0) := by
      have ml := mmin n hn
      by_cases eq : n=m
      · simp [eq,coeff]
      · have nonz : n-m ≠ 0 := by omega
        simp only [if_neg eq, coeff, if_neg nonz, add_zero]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show n-m+1 ≤ n by omega)
    calc
      _ ≤ ∑ n ∈ C, (coeff (n-m)+(if n=m then 1/(m:ℝ) else 0)) := Finset.sum_le_sum point
      _ = _ := by
        unfold weight; dsimp only [D]; rw [Finset.sum_image inj, Finset.sum_add_distrib]
        simp [hm]
  rw [ccard] at lim
  exact hs.trans (add_le_add_left lim _)

#print axioms bounded_weight
#print axioms color_amp
end F169.Radix

open OMA.S_erdos_169
open scoped BigOperators

namespace Darby169.Coloring

private def witnesses (k : ℕ) : Set ℕ :=
  {N | ∀ c : ℕ → Bool, ∃ a d : ℕ, 0 < d ∧
    (∀ i < k, 1 ≤ a + i*d ∧ a + i*d ≤ N) ∧ ∀ i < k, c (a+i*d) = c a}

private theorem same_other {u v w : Bool} (hu : u ≠ w) (hv : v ≠ w) : u = v := by
  cases u <;> cases v <;> cases w <;> simp_all

private theorem k_lt_W (k : ℕ) (hk : 3 ≤ k) (hW : W k ≠ 0) : k < W k := by
  classical
  have hn : (witnesses k).Nonempty := by
    by_contra he
    have hz : witnesses k = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have : W k = 0 := by change sInf (witnesses k) = 0; simp [hz]
    exact hW this
  have hm : W k ∈ witnesses k := Nat.sInf_mem hn
  by_contra! h
  obtain ⟨a,d,hd,hb,hc⟩ := hm (fun n => decide (n = 1))
  have hpos : 1 ≤ a := by simpa using (hb 0 (by omega)).1
  have hend := (hb (k-1) (by omega)).2
  have hdist := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
  simp only [Nat.mul_one] at hdist
  have ha : a = 1 := by omega
  have hn1 : a+1*d ≠ 1 := by omega
  have heq : decide (a+1*d = 1) = true := (hc 1 (by omega)).trans (by simp [ha])
  exact hn1 (of_decide_eq_true heq)

/-- The two-coloring one position before the threshold avoids every
monochromatic progression of length k. The `W=0` fallback is separate. -/
theorem exists_critical (k : ℕ) (hk : 3 ≤ k) (hW : W k ≠ 0) :
    ∃ c : ℕ → Bool, ¬ ∃ a d : ℕ, 0 < d ∧
      (∀ i < k, 1 ≤ a+i*d ∧ a+i*d ≤ W k-1) ∧ ∀ i < k, c (a+i*d) = c a := by
  classical
  by_contra! bad
  have hn : W k - 1 ∈ witnesses k := by
    intro c
    obtain ⟨a,d,hd,hb,hc⟩ := bad c
    exact ⟨a,d,hd,hb,hc⟩
  have le : W k ≤ W k-1 := Nat.sInf_le hn
  omega

/-- The final finite arithmetic step, using the harmonic mass of one
AP-free color class as its only analytic input. -/
theorem split_harmonic (k N : ℕ) (hk : 3 ≤ k) (hN : k ≤ N)
    (c : ℕ → Bool)
    (hc : ¬ ∃ a d : ℕ, 0 < d ∧ (∀ i < k, 1 ≤ a+i*d ∧ a+i*d ≤ N) ∧
              ∀ i < k, c (a+i*d) = c a)
    (F : ℝ)
    (amp : ∀ (C : Finset ℕ) (hC : C.Nonempty),
          C ⊆ Finset.Icc 1 N → ¬ HasAP (C : Set ℕ) k →
          ∑ n ∈ C, (1 : ℝ)/(n:ℝ) ≤
            (1 - (C.card : ℝ)/(2*(N:ℝ)))*(F-1) + 1/(C.min' hC : ℝ)) :
    (2/3:ℝ) * Real.log (N+1 : ℕ) ≤ F := by
  classical
  let I := Finset.Icc 1 N
  let A := I.filter (fun n => c n = c 1)
  let B := I.filter (fun n => c n ≠ c 1)
  have memA {n : ℕ} : n ∈ A ↔ (1 ≤ n ∧ n ≤ N) ∧ c n = c 1 := by simp [A,I]
  have memB {n : ℕ} : n ∈ B ↔ (1 ≤ n ∧ n ≤ N) ∧ c n ≠ c 1 := by simp [B,I]
  have A1 : 1 ∈ A := memA.mpr ⟨⟨by omega, by omega⟩,rfl⟩
  have ha : A.Nonempty := ⟨1,A1⟩
  have hb : B.Nonempty := by
    by_contra h
    apply hc
    refine ⟨1, 1, by omega, ?_, ?_⟩
    · intro i hi; constructor <;> omega
    · intro i hi
      by_contra hn
      exact h ⟨1+i*1,memB.mpr ⟨⟨by omega,by omega⟩,hn⟩⟩
  have hfreeA : ¬ HasAP (A : Set ℕ) k := by
    rintro ⟨a,d,hd,ht⟩
    have h0 : a ∈ A := by simpa using ht 0 (by omega)
    exact hc ⟨a,d,hd,fun i hi => (memA.mp (ht i hi)).1,
      fun i hi => (memA.mp (ht i hi)).2.trans (memA.mp h0).2.symm⟩
  have hfreeB : ¬ HasAP (B : Set ℕ) k := by
    rintro ⟨a,d,hd,ht⟩
    have h0 : a ∈ B := by simpa using ht 0 (by omega)
    apply hc
    refine ⟨a,d,hd,fun i hi => (memB.mp (ht i hi)).1,?_⟩
    intro i hi
    have h1 := (memB.mp (ht i hi)).2
    have h2 := (memB.mp h0).2
    exact same_other h1 h2
  have Apos : A ⊆ I := Finset.filter_subset _ _
  have Bpos : B ⊆ I := Finset.filter_subset _ _
  have hsum := add_le_add (amp A ha Apos hfreeA) (amp B hb Bpos hfreeB)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun _ x y => (memB.mp y).2 (memA.mp x).2)
  have unionAB : A ∪ B = I := by ext n; simp [A,B] <;> tauto
  have cardAB : A.card + B.card = N := by
    rw [← Finset.card_union_of_disjoint hdis,unionAB]; simp [I]
  have massAB : (∑ n ∈ A, (1:ℝ)/(n:ℝ)) + (∑ n ∈ B, (1:ℝ)/(n:ℝ)) =
      ∑ n ∈ I, (1:ℝ)/(n:ℝ) := by rw [← Finset.sum_union hdis,unionAB]
  have aone : A.min' ha = 1 := le_antisymm (Finset.min'_le _ _ A1) (memA.mp (Finset.min'_mem _ _)).1.1
  have btwo : 2 ≤ B.min' hb := by
    have h := memB.mp (Finset.min'_mem B hb)
    have hne : B.min' hb ≠ 1 := by intro he; exact h.2 (congrArg c he)
    omega
  have recipB : (1:ℝ)/(B.min' hb : ℝ) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast btwo
  have cadd : (A.card : ℝ) + (B.card : ℝ) = (N:ℝ) := by exact_mod_cast cardAB
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ratio : (A.card:ℝ)/(2*(N:ℝ))+(B.card:ℝ)/(2*(N:ℝ)) = 1/2 := by
    rw [← add_div,cadd]; field_simp
  have sumratio : (1 - (A.card:ℝ)/(2*(N:ℝ)))*(F-1) +
      (1 - (B.card:ℝ)/(2*(N:ℝ)))*(F-1) = (3/2)*(F-1) := by
    rw [← add_mul]; have : (1-(A.card:ℝ)/(2*(N:ℝ))) + (1-(B.card:ℝ)/(2*(N:ℝ))) = 3/2 := by linarith
    rw [this]
  rw [massAB,aone] at hsum
  simp only [Nat.cast_one, div_one] at hsum
  have hlog : Real.log (N+1 : ℕ) ≤ ∑ n ∈ I, (1:ℝ)/(n:ℝ) := by
    simpa [I,one_div,harmonic_eq_sum_Icc] using log_add_one_le_harmonic N
  linarith only [hsum,recipB,sumratio,hlog]

/-- Pointwise board statement obtained from the single-color amplification,
including the board's convention for the infimum of the empty set. -/
theorem pointwise_of_amplification (k : ℕ) (hk : 3 ≤ k)
    (amp : ∀ (N : ℕ), 0 < N → f k ≠ ⊤ →
           ∀ (C : Finset ℕ) (hC : C.Nonempty), C ⊆ Finset.Icc 1 N → ¬ HasAP (C : Set ℕ) k →
           ∑ n ∈ C, (1:ℝ)/(n:ℝ) ≤ (1 - (C.card:ℝ)/((2*N : ℕ) : ℝ))*((f k).toReal-1)
                 + 1/(C.min' hC : ℝ)) :
    ENNReal.ofReal ((2/3:ℝ)*Real.log (W k : ℝ)) ≤ f k := by
  by_cases hz : W k = 0
  · simp [hz]
  by_cases ht : f k = ⊤
  · simp [ht]
  obtain ⟨c,hc⟩ := exists_critical k hk hz
  have hn := k_lt_W k hk hz
  have hw : W k-1+1 = W k := by omega
  have hs := split_harmonic k (W k-1) hk (by omega) c hc (f k).toReal (by
    intro C hC hr hf
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using amp (W k - 1) (by omega) ht C hC hr hf)
  rw [hw] at hs
  simpa [ENNReal.ofReal_toReal ht] using ENNReal.ofReal_le_ofReal hs

#print axioms pointwise_of_amplification
end Darby169.Coloring

open OMA.S_erdos_169
open Filter
open scoped BigOperators

namespace Darby169.Coloring

private theorem one_le_f (k : ℕ) (hk : 3 ≤ k) : 1 ≤ f k := by
  classical
  let S : Finset ℕ := {1}
  have pos : ∀ n ∈ (S : Set ℕ), 0<n := by simp [S]
  have free : ¬ HasAP (S : Set ℕ) k := by
    rintro ⟨a,d,hd,h⟩
    have ha : a=1 := by simpa [S] using h 0 (by omega)
    have hb : a+d=1 := by simpa [S] using h 1 (by omega)
    omega
  have bound : (∑' n : (S : Set ℕ), (1:ENNReal)/(n:ℕ)) ≤ f k :=
    le_iSup_of_le (S : Set ℕ) (le_iSup_of_le ⟨pos,free⟩ le_rfl)
  have h1 := ENNReal.le_tsum (f := fun n : (S : Set ℕ) => (1:ENNReal)/(n:ℕ))
    (⟨1, by simp [S]⟩ : (S : Set ℕ))
  exact (by simpa using h1 : (1:ENNReal) ≤ _).trans bound

/-- Directly applies the pointwise bound to the quotient in the board conjecture.
The singleton witness also handles a possible zero denominator. -/
theorem ratio_of_pointwise (k : ℕ) (hk : 3 ≤ k)
    (h : ENNReal.ofReal ((2/3:ℝ)*Real.log (W k : ℝ)) ≤ f k) :
    ENNReal.ofReal (2/3:ℝ) ≤ f k / ENNReal.ofReal (Real.log (W k : ℝ)) := by
  apply (ENNReal.le_div_iff_mul_le (Or.inr (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_f k hk))))
    (Or.inl ENNReal.ofReal_ne_top)).2
  simpa only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2/3 by norm_num)] using h

theorem liminf_of_pointwise (h : ∀ k : ℕ, 3 ≤ k →
    ENNReal.ofReal ((2/3:ℝ)*Real.log (W k : ℝ)) ≤ f k) :
    ENNReal.ofReal (2/3:ℝ) ≤
      Filter.liminf (fun k : ℕ => f k / ENNReal.ofReal (Real.log (W k : ℝ))) atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk using ratio_of_pointwise k hk (h k hk)

#print axioms liminf_of_pointwise
end Darby169.Coloring

open OMA.S_erdos_169 Finset

namespace Darby169.WFinite

/-- The board's exact interval and equality-to-first-color convention. -/
def good (k N : ℕ) : Prop :=
  ∀ c : ℕ → Bool, ∃ a d : ℕ, 0 < d ∧
    (∀ i < k, 1 ≤ a + i*d ∧ a + i*d ≤ N) ∧ ∀ i < k, c (a+i*d) = c a

/-- A finite upper bound exists by summing coordinates on a Hales--Jewett line.
The fixed sum supplies the start and the number of variable coordinates supplies the step. -/
theorem exists_good (k : ℕ) : ∃ N, good k N := by
  classical
  by_cases h0 : k=0
  · subst k
    exact ⟨0, fun _ => ⟨1,1,by decide,by simp,by simp⟩⟩
  have hpos : 0<k := Nat.pos_of_ne_zero h0
  obtain ⟨ι, hi, lines⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) Bool
  letI : Fintype ι := hi
  refine ⟨1+Fintype.card ι*k,?_⟩
  intro color
  obtain ⟨L,col,mono⟩ := lines (fun v => color (1+∑ j, (v j).val))
  let fixed : ι → ℕ := fun j => ((L.idxFun j).map Fin.val).getD 0
  let free := univ.filter (fun j : ι => L.idxFun j=none)
  let a := 1+∑ j, fixed j
  have hd : 0<free.card := by
    obtain ⟨j,hj⟩ := L.proper
    exact Finset.card_pos.mpr ⟨j,by simp [free,hj]⟩
  have eval (x : Fin k) : 1+∑ j : ι, (L x j).val = a+x.val*free.card := by
    have hj (j : ι) : (L x j).val = fixed j + if L.idxFun j=none then x.val else 0 := by
      cases he : L.idxFun j <;> simp [Combinatorics.Line.coe_apply, fixed, he]
    simp_rw [hj]
    rw [sum_add_distrib,←Finset.sum_filter]
    simp [a,free,Nat.mul_comm,Nat.add_assoc]
  have top (x : Fin k) : 1+∑ j : ι, (L x j).val ≤ 1+Fintype.card ι*k := by
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _j : ι, k := Finset.sum_le_sum (fun j _ => (L x j).isLt.le)
      _ = _ := by simp
  refine ⟨a,free.card,hd,?_,?_⟩
  · intro i hi
    rw [← eval ⟨i,hi⟩]
    exact ⟨by omega,top _⟩
  · intro i hi
    have hu := mono (⟨i,hi⟩ : Fin k)
    have hz := mono (⟨0,hpos⟩ : Fin k)
    change color (1+∑ j : ι, (L ⟨i,hi⟩ j).val) = col at hu
    change color (1+∑ j : ι, (L ⟨0,hpos⟩ j).val) = col at hz
    rw [eval] at hu hz
    simpa using hu.trans hz.symm

theorem board_W_good (k : ℕ) : good k (W k) :=
  Nat.sInf_mem (s := {N | good k N}) (exists_good k)

theorem le_board_W {k : ℕ} (hk : 0<k) : k ≤ W k := by
  obtain ⟨a,d,hd,h,_⟩ := board_W_good k (fun _ => false)
  have ha : 1≤a := by simpa using (h 0 hk).1
  have hl := (h (k-1) (by omega)).2
  have hm := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
  simp only [Nat.mul_one] at hm
  omega

theorem log_W_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.log (W k : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < W k by have := le_board_W (k:=k) (by omega); omega)

/-- A lower bound proportional to log W(k) gives the corresponding lower bound
on the ratio used in Erdős 169, including the case f(k)=∞. -/
theorem ratio_of_log_mul {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal (r * Real.log (W k:ℝ)) ≤ f k) :
    ENNReal.ofReal r ≤ f k / ENNReal.ofReal (Real.log (W k:ℝ)) := by
  have hp := log_W_pos hk
  have hmul : ENNReal.ofReal r * ENNReal.ofReal (Real.log (W k:ℝ)) ≤ f k := by
    simpa only [ENNReal.ofReal_mul hr] using h
  have he := ENNReal.div_le_div_right hmul (ENNReal.ofReal (Real.log (W k:ℝ)))
  simpa only [ENNReal.mul_div_cancel_right (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
      ENNReal.ofReal_ne_top] using he

#print axioms board_W_good
#print axioms le_board_W
#print axioms ratio_of_log_mul
end Darby169.WFinite

namespace F169

open OMA.S_erdos_169

/-- Uniform lower bound for the reciprocal mass in terms of the two-color
van der Waerden number. -/
theorem two_thirds (k : ℕ) (hk : 3 ≤ k) :
    ENNReal.ofReal ((2/3 : ℝ) * Real.log (W k : ℝ)) ≤ f k :=
  Darby169.Coloring.pointwise_of_amplification k hk
    (fun N hN hfin C hc hr hf => Radix.color_amp hk hN hfin C hc hr hf)

theorem two_thirds_ratio (k : ℕ) (hk : 3 ≤ k) :
    ENNReal.ofReal (2/3 : ℝ) ≤ f k / ENNReal.ofReal (Real.log (W k : ℝ)) :=
  Darby169.WFinite.ratio_of_log_mul (by omega) (by norm_num) (two_thirds k hk)

theorem two_thirds_liminf :
    ENNReal.ofReal (2/3 : ℝ) ≤ Filter.liminf
      (fun k : ℕ => f k / ENNReal.ofReal (Real.log (W k : ℝ))) Filter.atTop :=
  Darby169.Coloring.liminf_of_pointwise two_thirds

#print axioms two_thirds
#print axioms two_thirds_ratio
#print axioms two_thirds_liminf
end F169

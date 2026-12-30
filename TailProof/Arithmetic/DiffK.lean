module

public import TailProof.Arithmetic.Diff
public import TailProof.Arithmetic.Prime

/-! A new prime in each integer part forces rational independence of
the real logarithms. -/

public section

namespace TailProof

theorem alpha_pow_not_rat {n : ℕ} (hn : 0 < n) (q : ℚ) : α ^ n ≠ (q : ℝ) := by
  intro h
  have hq : (α : ℂ) ^ n = q := by exact_mod_cast h
  obtain ⟨b, hb⟩ := (alpha_integral.pow n).mem_range_ratCast_iff.mp ⟨q, hq.symm⟩
  have hb' : (b : ℝ) = α ^ n := by exact_mod_cast hb
  have hb0 : 0 < b := by exact_mod_cast (hb'.symm ▸ pow_pos alpha_pos n : (0 : ℝ) < b)
  have hb1 : b < 1 := by
    have : (b : ℝ) < 1 := by rw [hb']; exact pow_lt_one₀ alpha_pos.le alpha_lt_one hn.ne'
    exact_mod_cast this
  omega

theorem gamma_zpow_rat {n : ℤ} {q : ℚ} (h : γ ^ n = (q : ℝ)) : n = 0 := by
  cases n with
  | ofNat n =>
    by_cases hn : n = 0
    · simp [hn]
    · exfalso
      apply alpha_pow_not_rat (Nat.pos_of_ne_zero hn) q⁻¹
      change γ ^ (n : ℤ) = (q : ℝ) at h
      rw [α, inv_pow, Rat.cast_inv, ← h, zpow_natCast]
  | negSucc n =>
    exfalso
    apply alpha_pow_not_rat (Nat.succ_pos n) q
    simpa [α, inv_pow, zpow_negSucc] using h

theorem cancel_unit {s : Finset PositiveIndex} {f : PositiveIndex → ℤ}
    (h : ∏ i ∈ s, a i.val ^ f i = 1) :
    ∏ i ∈ s, ((B i.val).natAbs : ℚ) ^ f i = 1 := by
  let N : ℤ := ∑ i ∈ s, (i.val : ℤ) * f i
  have hγ : γ ^ N = ∏ i ∈ s, (γ ^ i.val) ^ f i := by
    unfold N
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ gamma_pos.ne',
        zpow_mul, zpow_natCast, ih]
  have hu : (∏ i ∈ s, (γ ^ i.val) ^ f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (pow_ne_zero _ gamma_pos.ne')
  simp only [a, div_zpow, Finset.prod_div_distrib] at h
  have hb := (div_eq_one_iff_eq hu).mp h
  have hr : γ ^ N = ((∏ i ∈ s, ((B i.val).natAbs : ℚ) ^ f i : ℚ) : ℝ) := by
    rw [hγ, ← hb, Rat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Rat.cast_zpow, Rat.cast_natCast]
    have he : ((B i.val).natAbs : ℝ) = (B i.val : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (B_pos i.property).le]
    rw [he]
  rw [gamma_zpow_rat hr, zpow_zero] at hr
  exact_mod_cast hr.symm

theorem val_product (p : ℕ) [Fact p.Prime] (s : Finset PositiveIndex)
    (f : PositiveIndex → ℤ) :
    padicValRat p (∏ i ∈ s, ((B i.val).natAbs : ℚ) ^ f i) =
      ∑ i ∈ s, f i * (padicValNat p (B i.val).natAbs : ℤ) := by
  have h (i : PositiveIndex) : ((B i.val).natAbs : ℚ) ^ f i ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (B_pos i.property).ne'))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (h i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h j), ih, padicValRat.zpow, padicValRat.of_nat]

theorem independent_integer_parts
    {s : Finset PositiveIndex} {f : PositiveIndex → ℤ}
    (h : ∏ i ∈ s, ((B i.val).natAbs : ℚ) ^ f i = 1) :
    ∀ i ∈ s, f i = 0 := by
  classical
  intro i hi
  by_contra hfi
  let t := s.filter fun j => f j ≠ 0
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image Subtype.val
    ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  have hfm := (Finset.mem_filter.mp hm).2
  obtain ⟨p, hp', hd, he⟩ := newPrime m.val m.property
  have : Fact p.Prime := ⟨hp'⟩
  have hv := val_product p s f
  rw [h, padicValRat.one, Finset.sum_eq_single_of_mem m (Finset.mem_filter.mp hm).1] at hv
  · have hn : padicValNat p (B m.val).natAbs ≠ 0 :=
      (dvd_iff_padicValNat_ne_zero (Int.natAbs_ne_zero.mpr (B_pos m.property).ne')).mp hd
    exact mul_ne_zero hfm (Int.ofNat_ne_zero.mpr hn) hv.symm
  · intro j hj hjm
    by_cases hf : f j = 0
    · rw [hf, zero_mul]
    have hj' : j.val < m.val := lt_of_le_of_ne
      (hmax j (Finset.mem_filter.mpr ⟨hj, hf⟩)) (fun e => hjm (Subtype.ext e))
    rw [padicValNat.eq_zero_of_not_dvd (he _ j.property hj')]
    simp

theorem independent_factors
    {s : Finset PositiveIndex} {f : PositiveIndex → ℤ}
    (h : ∏ i ∈ s, a i.val ^ f i = 1) : ∀ i ∈ s, f i = 0 :=
  independent_integer_parts (cancel_unit h)

theorem independent_logs : LinearIndependent ℚ logFactor := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [linearIndependent_iff']
  intro s f h
  refine independent_factors ?_
  apply Complex.ofReal_injective
  have h' := congrArg Complex.exp h
  rw [Complex.exp_sum, Complex.exp_zero] at h'
  rw [Complex.ofReal_prod, Complex.ofReal_one, ← h']
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_zpow, zsmul_eq_mul, Complex.exp_int_mul, logFactor,
    ← Complex.ofReal_exp, Real.exp_log (a_pos i.property)]

end TailProof

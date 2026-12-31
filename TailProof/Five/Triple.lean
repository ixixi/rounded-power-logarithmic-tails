module

public import TailProof.Arithmetic.DiffK
public import TailProof.Arithmetic.LogIndependent
public import TailProof.Choice.Joint

/-! A fixed independent triple to adjoin to the first row. -/

public section

namespace TailProof

open OAI.NumberTheory.Transcendence

/-- Rational independence before removing the factor of `i`. -/
theorem threeLinearIndependent :
    LinearIndependent ℚ ![(Real.pi : ℂ) * Complex.I, (Real.log γ : ℂ), (Real.log 5 : ℂ)] := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro f h
  rw [Fin.sum_univ_three] at h
  change f 0 • ((Real.pi : ℂ) * Complex.I) + f 1 • (Real.log γ : ℂ) +
    f 2 • (Real.log 5 : ℂ) = 0 at h
  simp only [zsmul_eq_mul] at h
  have hi : (f 0 : ℝ) * Real.pi = 0 := by
    simpa only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.zero_im,
      Complex.intCast_im, Complex.intCast_re, zero_mul, mul_zero, mul_one,
      zero_add, add_zero] using congrArg Complex.im h
  have h₀ : f 0 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right Real.pi_ne_zero)
  have hr : (f 1 : ℝ) * Real.log γ + (f 2 : ℝ) * Real.log 5 = 0 := by
    simpa only [h₀, Int.cast_zero, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.intCast_re, Complex.intCast_im, Complex.zero_re, sub_zero]
      using congrArg Complex.re h
  have he := congrArg Real.exp (eq_neg_of_add_eq_zero_left hr)
  rw [← Real.log_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos gamma_pos _), Real.exp_neg,
    Real.exp_log (zpow_pos (by norm_num : (0 : ℝ) < 5) _)] at he
  have h₁ : f 1 = 0 := gamma_zpow_rat (q := ((5 : ℚ) ^ (f 2))⁻¹) (by
    simpa only [Rat.cast_inv, Rat.cast_zpow, Rat.cast_ofNat] using he)
  rw [h₁, Int.cast_zero, zero_mul, zero_add] at hr
  have h₂ : f 2 = 0 := Int.cast_eq_zero.mp
    ((mul_eq_zero.mp hr).resolve_right (Real.log_pos (by norm_num : (1 : ℝ) < 5)).ne')
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The first three entries of the five-number alternative. -/
theorem threeIndependent :
    AlgebraicIndependent k ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ)] := by
  let z : Fin 3 → ℂ := ![(Real.pi : ℂ) * Complex.I, (Real.log γ : ℂ), (Real.log 5 : ℂ)]
  have hz : ∀ i, Complex.exp (z i) ∈ k := by
    intro i
    fin_cases i
    · change Complex.exp ((Real.pi : ℂ) * Complex.I) ∈ k
      rw [Complex.exp_pi_mul_I]
      exact k.neg_mem k.one_mem
    · exact exp_realLog_mem gamma_pos gamma_mem
    · have h5 : ((5 : ℝ) : ℂ) ∈ k := by
        simp
      exact exp_realLog_mem (by norm_num : (0 : ℝ) < 5) h5
  have h := MixedTate.algebraicIndependent_logarithms _ z hz threeLinearIndependent
  let c : k := ⟨-Complex.I, k.neg_mem (mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ))⟩
  have hc : c ≠ 0 := fun e => neg_ne_zero.mpr Complex.I_ne_zero (congrArg Subtype.val e)
  have hn : ∀ i, (![c, 1, 1] : Fin 3 → k) i ≠ 0 := by
    intro i
    fin_cases i
    · exact hc
    · exact one_ne_zero
    · exact one_ne_zero
  have he : ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ)] =
      fun i => z i * algebraMap k ℂ (![c, 1, 1] i) := by
    funext i
    fin_cases i
    · change (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I * -Complex.I
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    · simp [z]
    · simp [z]
  rw [he]
  exact scaleIndependent h _ hn

end TailProof

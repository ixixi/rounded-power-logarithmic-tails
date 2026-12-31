module

public import TailProof.Norm.Value

/-! Rational linear functionals on all branches of logarithms of algebraic numbers. -/

@[expose] public noncomputable section

namespace TailProof

open Complex

/-- All complex logarithms of nonzero algebraic numbers. -/
def algLogs : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ k}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, exp_zero] using k.one_mem
  add_mem' := by
    intro x y hx hy
    change exp (x + y) ∈ k
    rw [exp_add]
    exact k.mul_mem hx hy
  smul_mem' := by
    intro q z hz
    change exp (q • z) ∈ k
    have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
    rw [mem_algebraicClosure_iff]
    apply IsAlgebraic.of_pow q.den_pos
    rw [← exp_nat_mul, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, ← mul_assoc,
      hq, exp_int_mul, ← mem_algebraicClosure_iff]
    exact zpow_mem (show exp z ∈ k from hz) _

theorem mem_algLogs {z : ℂ} : z ∈ algLogs ↔ IsAlgebraic ℚ (exp z) :=
  mem_algebraicClosure_iff

variable (p : ℕ) [Fact p.Prime]

/-- Pull the normalized norm valuation back through the exponential. -/
def logVal : algLogs →ₗ[ℚ] ℚ :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun z => normVal p (exp z)
    map_zero' := by
      change normVal p (exp 0) = 0
      rw [exp_zero]
      simpa using normVal_rat p 1
    map_add' := by
      intro z w
      change normVal p (exp ((z : ℂ) + w)) = _
      rw [exp_add, normVal_mul p (mem_algLogs.mp z.property) (mem_algLogs.mp w.property)
        (exp_ne_zero _) (exp_ne_zero _)]
  }

theorem logVal_apply (z : algLogs) : logVal p z = normVal p (exp z) := rfl

theorem logVal_finite (z : algLogs) :
    {q : ℕ | ∃ h : Fact q.Prime, @logVal q h z ≠ 0}.Finite := by
  apply (normVal_finite (exp z)).subset
  rintro q ⟨h, hq⟩
  exact hq

theorem logVal_rat (z : algLogs) {q : ℚ} (h : exp z = (q : ℂ)) :
    logVal p z = (padicValRat p q : ℚ) := by
  rw [logVal_apply, h, normVal_rat]

theorem logVal_unit (z : algLogs) (hu : IsIntegral ℤ (exp z)) (hi : IsIntegral ℤ (exp z)⁻¹) :
    logVal p z = 0 :=
  normVal_unit p hu hi

theorem logVal_gamma (z : algLogs) (h : exp z = (γ : ℂ)) :
    logVal p z = 0 := by
  apply logVal_unit
  · rw [h]
    exact gamma_integral
  · rw [h, ← ofReal_inv]
    exact alpha_integral

theorem logVal_a (z : algLogs) {j : ℕ} (hj : 0 < j) (h : exp z = (a j : ℂ)) :
    logVal p z = (padicValNat p (B j).natAbs : ℚ) := by
  have hb : (B j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (B_pos hj).ne'
  have hu : ((γ : ℂ) ^ j)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr gamma_pos.ne'))
  have hi : IsIntegral ℤ ((γ : ℂ) ^ j)⁻¹ := by
    rw [← inv_pow, ← ofReal_inv]
    exact alpha_integral.pow j
  have hi' : IsIntegral ℤ (((γ : ℂ) ^ j)⁻¹)⁻¹ := by rw [inv_inv]; exact gamma_integral.pow j
  rw [logVal_apply, h, a, ofReal_div, ofReal_intCast, ofReal_pow, div_eq_mul_inv,
    normVal_mul p (mem_algebraicClosure_iff.mp <| k.intCast_mem _) hi.tower_top.isAlgebraic hb hu,
    normVal_unit p hi hi', add_zero, ← Rat.cast_intCast, normVal_rat p, padicValRat.of_int,
    Int.cast_natCast]
  rfl

end TailProof

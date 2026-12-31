module

public import TailProof.Choice.Joint
public import TailProof.Products.Value
public import TailProof.Products.Function

/-! The orbit condition for the diagonal system, the ratio of the real
Lehmer roots, and why the logarithm theorem applies only after differencing. -/

public section

namespace TailProof

open Products

/-- Each diagonal entry of the product system is invertible along the orbit. -/
theorem orbitEntry_ne_zero (d : J) (n : ℕ) :
    (factorPoly d).eval (point n : ℂ) ≠ 0 := by
  have hd := d.property.1
  rw [factorPoly_point]
  exact Complex.ofReal_ne_zero.mpr (a_pos (by positivity)).ne'

/-- The real Lehmer polynomial with parameters (5,1) and its root ratio. -/
theorem lehmer_roots :
    (∀ x : ℝ, x ^ 2 - Real.sqrt 5 * x + 1 =
      (x - Real.goldenRatio) * (x - Real.goldenRatio⁻¹)) ∧
      Real.goldenRatio / Real.goldenRatio⁻¹ = γ := by
  have hi : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [Real.goldenRatio_sq]
  constructor
  · intro x
    have hs : Real.sqrt 5 = 2 * Real.goldenRatio - 1 := by
      unfold Real.goldenRatio
      ring
    rw [hi, hs]
    nlinarith [Real.goldenRatio_sq]
  · rw [div_inv_eq_mul, gamma_eq_golden_sq, pow_two]

/-- Each exponential of a row logarithm lies outside the algebraic numbers. -/
theorem exp_Y_transcendental (d : J) (r : ℕ) :
    Transcendental k (Complex.exp (Y d r : ℂ)) := by
  have hd := d.property.1
  have hx : 0 < X d r := M_pos (by positivity)
  rw [Y, ← Complex.ofReal_exp, Real.exp_log hx]
  choose c hc he using fun e : J => X_eq_mul e r
  rw [he d]
  exact (scaleIndependent productAI c hc).transcendental d

end TailProof

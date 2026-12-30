module

public import TailProof.Products.FunctionOrbit

/-! The infinite product and independence of its monomials over complex
polynomials, using just the geometric orbit in the unit disk. -/

@[expose] public noncomputable section

namespace TailProof

open Products Polynomial Filter

def productFunction (d : J) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (factorPoly d).eval (z ^ (5 ^ j : ℕ))

theorem productFunction_point (d : J) (n : ℕ) :
    productFunction d (point n) = M (d.val * 5 ^ n) := by
  have hd := d.property.1
  have hp := (M_hasProd (show 0 < d.val * 5 ^ n by positivity)).map
    Complex.ofRealHom Complex.continuous_ofReal
  rw [productFunction, ← show (∏' j : ℕ, (a (d.val * 5 ^ n * 5 ^ j) : ℂ)) =
    (M (d.val * 5 ^ n) : ℂ) from hp.tprod_eq]
  apply tprod_congr
  intro j
  rw [mul_assoc, ← pow_add, ← factorPoly_point]
  simp [point, pow_add, pow_mul]

theorem productFunction_converges (d : J) {z : ℂ} (hz : ‖z‖ < 1) :
    Multipliable (fun j : ℕ => (factorPoly d).eval (z ^ (5 ^ j : ℕ))) ∧
    productFunction d z ≠ 0 := by
  have hd := d.property.1
  let x := fun j : ℕ => z ^ (d.val * 5 ^ j)
  have hx (j : ℕ) : ‖x j‖ < 1 := by
    rw [show x j = z ^ (d.val * 5 ^ j) from rfl, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
  let u := fun j : ℕ => - x j + (x j) ^ 2
  have hu : Summable fun j => ‖u j‖ := by
    have hs : Summable fun j => ‖x j‖ := by
      simpa only [x, norm_pow, Function.comp_def] using
        (summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
          (row_strictMono hd).injective
    apply (hs.add hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    apply (norm_add_le _ _).trans
    rw [norm_neg, norm_pow (x j) 2]
    exact add_le_add le_rfl (pow_le_of_le_one (norm_nonneg _) (hx j).le (by decide : (2 : ℕ) ≠ 0))
  have hn (j : ℕ) : 1 + u j ≠ 0 := by
    intro h
    have he : (x j) ^ 3 = -1 := by
      unfold u at h
      linear_combination (x j + 1) * h
    have := congrArg norm he
    rw [norm_pow, norm_neg, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) (hx j) (by decide : 3 ≠ 0)).ne this
  have heq : (fun j : ℕ => (factorPoly d).eval (z ^ (5 ^ j : ℕ))) = fun j => 1 + u j := by
    funext j
    rw [eval_factorPoly, ← pow_mul, mul_comm]
    unfold u x
    ring
  unfold productFunction
  rw [heq]
  exact ⟨multipliable_one_add_of_summable hu, tprod_one_add_ne_zero_of_summable hn hu⟩

theorem productFunction_step (d : J) {z : ℂ} (hz : ‖z‖ < 1) :
    productFunction d z = (factorPoly d).eval z * productFunction d (z ^ 5) := by
  have hz5 : ‖z ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hs (j : ℕ) : z ^ (5 ^ (j + 1) : ℕ) = (z ^ 5) ^ (5 ^ j : ℕ) := by
    rw [pow_succ', pow_mul]
  have h := tprod_eq_zero_mul' (f := fun j => (factorPoly d).eval (z ^ (5 ^ j : ℕ)))
    (by simp only [hs]; exact (productFunction_converges d hz5).1)
  simpa only [productFunction, hs, pow_zero, pow_one] using h

/-- Polynomial-coefficient formulation of algebraic independence over
`ℂ(z)`. It suffices to have a relation on any punctured neighborhood
of zero. The indices of the monomials may be any finite type. -/
theorem functionAI {ι β : Type*} [Fintype ι] [Fintype β] {d : ι → J} {e : β → ι → ℕ}
    (hd : Function.Injective d) (he : Function.Injective e)
    (f : β → ℂ[X]) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r →
      ∑ i, (f i).eval z * mono (fun j => productFunction (d j) z) (e i) = 0) :
    ∀ i, f i = 0 := by
  classical
  let D (j : ι) := Finset.univ.sup (fun i => e i j)
  let b (i : β) := D - e i
  have hb (i : β) : D = e i + b i := by
    symm
    exact add_tsub_cancel_of_le (fun j => Finset.le_sup (f := fun k => e k j) (Finset.mem_univ i))
  have hbi : Function.Injective b := by
    intro i j hij
    exact he (add_right_cancel ((hb i).symm.trans ((hb j).trans (by rw [hij]))))
  let u (i : β) (n : ℕ) := mono (fun j => productFunction (d j) (point n)) (e i)
  have hn (n : ℕ) : ‖(point n : ℂ)‖ = point n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (point_pos n)]
  have hu (i n) : u i n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _
      (productFunction_converges (d j) (by rw [hn]; exact point_lt_one n)).2
  have hs (i n) : u i n = (stepPoly d (e i)).eval (point n : ℂ) * u i (n + 1) := by
    simp only [u, mono, stepPoly, eval_prod, eval_pow, point_step, Complex.ofReal_pow,
      ← Finset.prod_mul_distrib, ← mul_pow]
    exact Finset.prod_congr rfl (fun j _ => congrArg (· ^ e i j)
      (productFunction_step (d j) (by rw [hn]; exact point_lt_one n)))
  have hs' (i n) : u i (n + 1) * (stepPoly d D).eval (point n : ℂ) =
      u i n * (stepPoly d (b i)).eval (point n : ℂ) := by
    rw [hb i, stepPoly_add, eval_mul, hs i n]
    ring
  have hf' : ∀ᶠ n in atTop, ∑ i, (f i).eval (point n : ℂ) * u i n = 0 := by
    filter_upwards [point_tendsto.eventually (gt_mem_nhds hr)] with n h
    exact hf _ (by rw [hn]; exact point_pos n) (by rw [hn]; exact h)
  intro i
  exact orbit_independent hd hbi u hu _ hs' Finset.univ f hf' i (Finset.mem_univ _)

theorem productFunction_zero (d : J) : productFunction d 0 = 1 := by
  have hz (j : ℕ) : (factorPoly d).eval ((0 : ℂ) ^ (5 ^ j : ℕ)) = 1 := by
    rw [zero_pow (by positivity)]
    simp [eval_factorPoly, d.property.1.ne']
  simp only [productFunction, hz, tprod_one]

/-- Rational coefficients over the algebraic numbers. The hypothesis
only tests points where every coefficient is defined. An extra common
denominator makes the cleared relation vanish even at the poles. -/
theorem functionAI_ratFunc {ι β : Type*} [Fintype ι] [Fintype β] {d : ι → J} {e : β → ι → ℕ}
    (hd : Function.Injective d) (he : Function.Injective e)
    (f : β → RatFunc k) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r →
      (∀ i, (f i).denom.eval₂ (algebraMap k ℂ) z ≠ 0) →
      ∑ i, RatFunc.eval (algebraMap k ℂ) z (f i) *
        mono (fun j => productFunction (d j) z) (e i) = 0) :
    ∀ i, f i = 0 := by
  classical
  let N (i : β) := (f i).num.map (algebraMap k ℂ)
  let D (i : β) := (f i).denom.map (algebraMap k ℂ)
  let U (i : β) := ∏ j ∈ Finset.univ.erase i, D j
  let G := ∏ i, D i
  have hG (i : β) : G = D i * U i :=
    (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)).symm
  let F (i : β) := G * (N i * U i)
  have hF : ∀ i, F i = 0 := by
    apply functionAI hd he F hr
    intro z hz hz'
    by_cases hg : G.eval z = 0
    · simp [F, eval_mul, hg]
    have hD (i : β) : (f i).denom.eval₂ (algebraMap k ℂ) z ≠ 0 := by
      rw [hG i, eval_mul] at hg
      simpa only [D, eval_map] using (mul_ne_zero_iff.mp hg).1
    rw [← mul_zero (G.eval z * G.eval z), ← hf z hz hz' hD, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (G * (N i * U i)).eval z * _ = _
    rw [eval_mul, eval_mul, hG i, eval_mul]
    simp only [N, D, eval_map, RatFunc.eval]
    have hdi := hD i
    field_simp
  have hD (i : β) : D i ≠ 0 := Polynomial.map_ne_zero (f i).denom_ne_zero
  intro i
  by_contra hi
  have hU : U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hD _
  have hN : N i ≠ 0 := Polynomial.map_ne_zero (RatFunc.num_ne_zero hi)
  exact mul_ne_zero (show G ≠ 0 by rw [hG i]; exact mul_ne_zero (hD i) hU)
    (mul_ne_zero hN hU) (hF i)

end TailProof

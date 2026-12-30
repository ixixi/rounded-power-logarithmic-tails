module

public import TailProof.Products.ValueApprox
public import TailProof.Products.ValueLinear
public import TailProof.Products.NormDescent

/-! Replacing inverse power series by polynomial factors on a finite
shift of the orbit. The common factor tends to one. -/

@[expose] public noncomputable section

namespace TailProof.Products

open Filter Polynomial

variable {ι β : Type} [Fintype ι] [Fintype β]

theorem polynomial_limit {l : ℕ} (hl : 0 < l) {P : ℝ[X]}
    (hp : Polynomial.X ^ (4*l) ∣ P) :
    Tendsto (fun n => P.eval (point n) / point n ^ (2*l)) atTop (nhds 0) := by
  obtain ⟨Q, rfl⟩ := hp
  have ht := (point_ratio (show 2*l < 4*l by omega)).mul
    (Q.continuous.continuousAt.tendsto.comp point_tendsto)
  rw [zero_mul] at ht
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply, eval_mul, eval_pow, eval_X]
  ring

theorem weighted_limit (d : ι → J) (e : β → ι → ℕ) {l r : ℕ}
    (hl : 0 < l) (hr : 2*l < 5 ^ r) (c : β × Fin l → ℤ) (P : β × Fin l → ℚ[X])
    (hp : Polynomial.X ^ (4*l) ∣ interpolation (fun i => target d (e i)) P c) :
    Tendsto (fun n => (∑ x, (c x : ℝ) * prefixMono d (e x.1) (n+r) *
      aeval (point n) (P x)) / point n ^ (2*l)) atTop (nhds 0) := by
  let E (x : β × Fin l) (n : ℕ) := (c x : ℝ) *
    ((prefixMono d (e x.1) (n+r) - target d (e x.1)) / point n ^ (2*l)) *
      aeval (point n) (P x)
  have hE (x : β × Fin l) : Tendsto (E x) atTop (nhds 0) := by
    have h := (((mono_approximates d (e x.1) hr).2).const_mul (c x : ℝ)).mul
      ((P x).continuousAt_aeval.tendsto.comp point_tendsto)
    rw [mul_zero, zero_mul] at h
    exact h
  have hsum := tendsto_finsetSum Finset.univ (fun x _ => hE x)
  rw [Finset.sum_const_zero] at hsum
  have h := (polynomial_limit hl hp).add hsum
  rw [add_zero] at h
  refine h.congr fun n => ?_
  simp only [interpolation, eval_finsetSum, eval_mul, eval_C, eval_map, Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [E, aeval_def]
  ring

theorem auxiliary_limit (d : ι → J) (e : β → ι → ℕ) (V : Submodule ℚ ℝ)
    [Module.Finite ℚ V] (hv : ∀ i, target d (e i) ∈ V)
    (hdim : 4 * Module.finrank ℚ V < Fintype.card β) {l : ℕ} (hl : 0 < l) :
    ∃ c : β × Fin l → ℤ, (∃ x, c x ≠ 0) ∧
      Tendsto (fun n => auxiliary d e c n / point n ^ (2*l)) atTop (nhds 0) := by
  classical
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2*l) (by decide : (1 : ℕ) < 5)
  let S (i : β) := shiftPoly d (e i) r
  let T (i : β) := ∏ j ∈ Finset.univ.erase i, S j
  let H := ∏ i, S i
  let P (x : β × Fin l) := Polynomial.X ^ x.2.val * T x.1
  have hH (i : β) : H = S i * T i :=
    (Finset.mul_prod_erase Finset.univ S (Finset.mem_univ i)).symm
  have hH0 : aeval (0 : ℝ) H = 1 := by
    have he : H.eval 0 = 1 := by
      rw [show H = ∏ i, S i from rfl, eval_prod]
      exact Finset.prod_eq_one fun _ _ => shiftPoly_zero _ _ _
    rw [← coeff_zero_eq_eval_zero] at he
    rw [aeval_def, eval₂_at_zero, he, map_one]
  have ht := H.continuousAt_aeval.tendsto.comp point_tendsto
  rw [hH0] at ht
  obtain ⟨c, hc, hp⟩ := integer_interpolation V hl hdim (fun i => target d (e i)) hv P
  refine ⟨c, hc, ?_⟩
  have h := (weighted_limit d e hl hr c P hp).div ht one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with n hn
  have hsum : (∑ x, (c x : ℝ) * prefixMono d (e x.1) (n+r) *
      aeval (point n) (P x)) = auxiliary d e c n * aeval (point n) H := by
    rw [auxiliary, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [hH x.1, ← shiftPoly_point, show P x = Polynomial.X ^ x.2.val * T x.1 from rfl,
      map_mul, map_mul, map_pow, aeval_X]
    unfold S
    ring
  change (_ / point n ^ (2*l)) / aeval (point n) H = _
  change aeval (point n) H ≠ 0 at hn
  rw [hsum, div_right_comm, mul_div_cancel_right₀ _ hn]

end TailProof.Products

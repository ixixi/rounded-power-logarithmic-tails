module

public import TailProof.Products.Norm

/-! A nonzero integral combination of bounded degree cannot tend to
zero after normalization by the cost of the conjugate embedding. -/

@[expose] public noncomputable section

namespace TailProof.Products

open Filter Polynomial

variable {ι β : Type} [Fintype ι] [Fintype β]

def auxiliary (d : ι → J) (e : β → ι → ℕ) {l : ℕ} (c : β × Fin l → ℤ) (n : ℕ) : ℝ :=
  ∑ x, (c x : ℝ) * point n ^ x.2.val * prefixMono d (e x.1) n

theorem auxiliary_nonzero {d : ι → J} {e : β → ι → ℕ} (hd : Function.Injective d)
    (he : Function.Injective e) {l : ℕ} {c : β × Fin l → ℤ} (hc : ∃ x, c x ≠ 0) :
    ¬ ∀ᶠ n in atTop, auxiliary d e c n = 0 := by
  intro h
  let f (i : β) : ℂ[X] := ∑ j : Fin l, C (c (i,j) : ℂ) * Polynomial.X ^ j.val
  have hf : ∀ᶠ n in atTop, ∑ i, (f i).eval (point n : ℂ) *
      (prefixMono d (e i) n : ℂ) = 0 := by
    filter_upwards [h] with n hn
    simpa only [auxiliary, Fintype.sum_prod_type, f, eval_finsetSum, eval_mul,
      eval_C, eval_pow, eval_X, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_zero]
      using congrArg Complex.ofReal hn
  obtain ⟨⟨i,j⟩, hij⟩ := hc
  have hi := prefix_independent hd he Finset.univ f hf i (Finset.mem_univ _)
  have heq := congrArg (fun p : ℂ[X] => p.coeff j.val) hi
  simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, coeff_zero] at heq
  exact hij (by simpa using heq)

theorem paired_auxiliary (d : ι → J) (e : β → ι → ℕ) {l : ℕ}
    (c : β × Fin l → ℤ) (n : ℕ) :
    Paired (auxiliary d e c n)
      (∑ x, (c x : ℝ) * (prefixMono d (e x.1) n * γ ^
        ((5 ^ n) * x.2.val + weight d (e x.1) * conjugateCost n))) := by
  apply Paired.sum
  intro x _
  have ht : Paired (point n) (γ ^ (5 ^ n : ℕ)) := Paired.generators.pow _
  have h := ((Paired.int (c x)).mul (ht.pow x.2.val)).mul (paired_mono d (e x.1) n)
  rw [pow_add, pow_mul]
  convert h using 1
  ring

theorem conjugate_bound (d : ι → J) (e : β → ι → ℕ) {l : ℕ}
    (hw : ∀ i, weight d (e i) ≤ l) (c : β × Fin l → ℤ) (n : ℕ) :
    |(∑ x, (c x : ℝ) * (prefixMono d (e x.1) n * γ ^
      ((5 ^ n) * x.2.val + weight d (e x.1) * conjugateCost n))) * point n ^ (2 * l)| ≤
      ∑ x, |(c x : ℝ)| := by
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  have hm : (5 ^ n) * x.2.val + weight d (e x.1) * conjugateCost n ≤ (5 ^ n) * (2*l) := by
    rw [two_mul l, Nat.mul_add, mul_comm _ l]
    apply Nat.add_le_add
    · rw [mul_comm l]; exact Nat.mul_le_mul_left _ x.2.isLt.le
    · exact Nat.mul_le_mul (hw x.1) (by have := conjugateCost_exact n; omega)
  rw [mul_assoc (c x : ℝ), mul_assoc (prefixMono d (e x.1) n), abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_mul, abs_of_pos (prefixMono_pos _ _ _), point, α, inv_pow, inv_pow, ← pow_mul,
    ← div_eq_mul_inv]
  have hg := gamma_pos
  rw [abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_right (prefixMono_pos _ _ _).le
    ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ gamma_gt_one.le hm))).trans
      (prefixMono_le_one _ _ _)

theorem norm_descent {d : ι → J} {e : β → ι → ℕ}
    (hd : Function.Injective d) (he : Function.Injective e) {l : ℕ}
    (hw : ∀ i, weight d (e i) ≤ l) {c : β × Fin l → ℤ} (hc : ∃ x, c x ≠ 0)
    (hlim : Tendsto (fun n => auxiliary d e c n / point n ^ (2 * l)) atTop (nhds 0)) :
    False := by
  let K := ∑ x, |(c x : ℝ)|
  have ht := hlim.abs.mul_const K
  rw [abs_zero, zero_mul] at ht
  apply auxiliary_nonzero hd he hc
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra h0
  have hl := (paired_auxiliary d e c n).norm_lower h0
  apply (not_le.mpr hn)
  apply hl.trans
  nth_rw 1 [← div_mul_cancel₀ (auxiliary d e c n) (pow_ne_zero (2*l) (point_pos n).ne'),
    mul_assoc, abs_mul, mul_comm (point n ^ (2*l))]
  exact mul_le_mul_of_nonneg_left (conjugate_bound d e hw c n) (abs_nonneg _)

end TailProof.Products

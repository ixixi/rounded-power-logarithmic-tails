module

public import TailProof.Products.Floor

/-! Möbius inversion, reciprocity and a strict lower bound for the normalized
cyclotomic value at the square of the golden ratio. -/

@[expose] public noncomputable section

namespace TailProof

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def cycloFactor (n : ℕ) : ℝ := α ^ n.totient * eval γ (cyclotomic n ℝ)

theorem cycloFactor_prod (n : ℕ) (hn : 0 < n) :
    ∏ j ∈ n.divisors, cycloFactor j = 1 - α ^ n := by
  unfold cycloFactor
  rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient,
    ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn, eval_sub, eval_pow, eval_X, eval_one]
  rw [mul_sub, ← mul_pow, mul_comm α, gamma_mul_alpha, one_pow, mul_one]

theorem cycloFactor_moebius (n : ℕ) (hn : 0 < n) :
    cycloFactor n = ∏ j ∈ n.divisors, (1 - α ^ j) ^ μ (n / j) := by
  have h := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero (f := cycloFactor)
    (g := fun n => 1 - α ^ n)
    (fun n _ => (mul_pos (pow_pos alpha_pos _) (cyclotomic_pos' n gamma_gt_one)).ne')
    (fun n hn => (sub_pos.mpr (pow_lt_one₀ alpha_pos.le alpha_lt_one hn.ne')).ne')).mp
      cycloFactor_prod n hn
  exact h.symm.trans (Nat.prod_divisorsAntidiagonal' (fun i j => (1 - α ^ j) ^ μ i))

theorem cycloFactor_reciprocal (n : ℕ) (hn : 1 < n) :
    cycloFactor n = eval α (cyclotomic n ℝ) := by
  let f : ℕ → ℝ := fun j => (if j = 1 then (-1 : ℝ) else 1) * eval α (cyclotomic j ℝ)
  have hprod : ∀ n > 0, ∏ j ∈ Nat.divisors n, f j = 1 - α ^ n := by
    intro t ht
    unfold f
    rw [prod_mul_distrib, ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one ht, eval_sub,
      eval_pow, eval_X, eval_one, prod_ite_eq' _ _ (fun _ => (-1 : ℝ)),
      ite_eq_left (Nat.one_mem_divisors.mpr ht.ne')]
    ring
  have hne : ∀ j > 0, f j ≠ 0 := by
    intro j hj
    have e : ∏ i ∈ j.divisors, f i ≠ 0 := by
      rw [hprod j hj]
      exact (sub_pos.mpr (pow_lt_one₀ alpha_pos.le alpha_lt_one hj.ne')).ne'
    exact prod_ne_zero_iff.mp e j (Nat.mem_divisors.mpr ⟨dvd_refl _, hj.ne'⟩)
  have h := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero hne (g := fun n => 1 - α ^ n)
    (fun j hj => (sub_pos.mpr (pow_lt_one₀ alpha_pos.le alpha_lt_one hj.ne')).ne')).mp
      hprod n (by omega)
  rw [cycloFactor_moebius n (by omega),
    ← Nat.prod_divisorsAntidiagonal' (fun i j => (1 - α ^ j) ^ μ i), h]
  simp [f, hn.ne']

theorem cycloFactor_ge_prod (n : ℕ) (hn : 0 < n) :
    ∏ j ∈ n.divisors, (1 - α ^ j) ≤ cycloFactor n := by
  rw [cycloFactor_moebius n hn]
  have hpos : ∀ j ∈ n.divisors, 0 < 1 - α ^ j := fun j hj =>
    sub_pos.mpr (pow_lt_one₀ alpha_pos.le alpha_lt_one (Nat.pos_of_mem_divisors hj).ne')
  apply Finset.prod_le_prod₀ (fun i hi => (hpos i hi).le)
  intro j hj
  have hl := abs_moebius_le_one (n := n / j)
  have hu : 1 - α ^ j ≤ 1 := sub_le_self _ (pow_pos alpha_pos _).le
  have hlo := hpos j hj
  have hle : -1 ≤ μ (n / j) ∧ μ (n / j) ≤ 1 := abs_le.mp hl
  have hcases : μ (n / j) = -1 ∨ μ (n / j) = 0 ∨ μ (n / j) = 1 := by omega
  rcases hcases with e | e | e
  · rw [e, zpow_neg_one]
    exact hu.trans (one_le_inv₀ hlo |>.mpr hu)
  · simpa only [e, zpow_zero] using hu
  · rw [e, zpow_one]

theorem prodOneSubAlpha (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) :
    1 - ∑ j ∈ s, α ^ j ≤ ∏ j ∈ s, (1 - α ^ j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hp : 0 ≤ 1 - α ^ a :=
      sub_nonneg.mpr (pow_lt_one₀ alpha_pos.le alpha_lt_one (hs a (by simp)).ne').le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih fun j hj => hs j (mem_insert_of_mem hj)) hp)
    have hs' : 0 ≤ ∑ j ∈ s, α ^ j := sum_nonneg fun _ _ => (pow_pos alpha_pos _).le
    nlinarith [mul_nonneg (pow_pos alpha_pos a).le hs']

theorem cycloFactor_lower (n : ℕ) (hn : 0 < n) :
    1 - α - α ^ 2 ≤ cycloFactor n := by
  have h1 := Nat.one_mem_divisors.mpr hn.ne'
  let s := n.divisors.erase 1
  have hs : s ⊆ Finset.Ico 2 (n + 1) := by
    intro j hj
    obtain ⟨hjne, hjn⟩ := mem_erase.mp hj
    have := Nat.pos_of_mem_divisors hjn
    have := Nat.divisor_le hjn
    exact mem_Ico.mpr (by omega)
  have hsum : ∑ j ∈ s, α ^ j ≤ α ^ 2 / (1 - α) := by
    exact (sum_le_sum_of_subset_of_nonneg hs fun j _ _ => (pow_pos alpha_pos j).le).trans
      (geom_sum_Ico_le_of_lt_one alpha_pos.le alpha_lt_one)
  refine le_trans ?_ (cycloFactor_ge_prod n hn)
  rw [← mul_prod_erase _ _ h1, pow_one]
  have ha := sub_pos.mpr alpha_lt_one
  have heq : 1 - α - α ^ 2 = (1 - α) * (1 - α ^ 2 / (1 - α)) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_left hsum 1).trans
    (prodOneSubAlpha s fun j hj => Nat.pos_of_mem_divisors (mem_erase.mp hj).2)) ha.le

theorem golden_bound_base :
    Real.goldenRatio ^ 6 * (1 - α - α ^ 2) = 4 * Real.goldenRatio + 2 := by
  have ha : α = 1 - Real.goldenRatio + 1 := by
    linarith [gamma_add_alpha, gamma_eq_golden_sq, Real.goldenRatio_sq]
  rw [ha]
  linear_combination (2 + 2 * Real.goldenRatio + 2 * Real.goldenRatio ^ 3 -
    2 * Real.goldenRatio ^ 4 + 4 * Real.goldenRatio ^ 5 - Real.goldenRatio ^ 6) *
      Real.goldenRatio_sq

theorem golden_bound (s : ℕ) (hs : 6 ≤ s) :
    (s : ℝ) + 1 < Real.goldenRatio ^ s * (1 - α - α ^ 2) := by
  have hp : (3 : ℝ) / 2 < Real.goldenRatio := by
    unfold Real.goldenRatio
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  induction s, hs using Nat.le_induction with
  | base => rw [golden_bound_base]; norm_num; linarith
  | succ s hs ih =>
    push_cast
    rw [pow_succ, mul_right_comm]
    have hs' : 6 ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith [mul_lt_mul_of_pos_right ih Real.goldenRatio_pos]

theorem totient_six_mul (m : ℕ) (hm : 3 ≤ m) : 6 ≤ (6 * m).totient := by
  have ht := Nat.totient_pos.mpr (show 0 < 6 * m by omega)
  by_cases he : 2 ∣ m
  · obtain ⟨r, hr⟩ := he
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have hdiv : p * 12 ∣ 6 * m := by
      rw [hr, Nat.mul_comm p, ← mul_assoc]
      exact Nat.mul_dvd_mul_left 12 hd
    refine le_trans ?_ (Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd hdiv))
    have := hp.two_le
    by_cases h : p ∣ 12
    · rw [Nat.totient_mul_of_prime_of_dvd hp h, show Nat.totient 12 = 4 by decide]
      omega
    · have hne : p ≠ 2 := by rintro rfl; exact h (by decide)
      rw [Nat.totient_mul_of_prime_of_not_dvd hp h, show Nat.totient 12 = 4 by decide]
      omega
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hdiv : p * 6 ∣ 6 * m := by rw [mul_comm]; exact Nat.mul_dvd_mul_left 6 hd
    refine le_trans ?_ (Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd hdiv))
    have := hp.two_le
    have hne : p ≠ 2 := by rintro rfl; exact he hd
    by_cases h : p ∣ 6
    · rw [Nat.totient_mul_of_prime_of_dvd hp h, show Nat.totient 6 = 2 by decide]
      omega
    · have h3 : p ≠ 3 := by rintro rfl; exact h (by decide)
      rw [Nat.totient_mul_of_prime_of_not_dvd hp h, show Nat.totient 6 = 2 by decide]
      omega

theorem prime_le_totient_succ {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) :
    p ≤ n.totient + 1 := by
  have h := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)
  rw [Nat.totient_prime hp] at h
  omega

end TailProof

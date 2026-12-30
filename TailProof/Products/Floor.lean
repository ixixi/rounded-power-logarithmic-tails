module

public import TailProof.Products.Basic

/-! The trace recurrence and the two exact tail formulae. The floor argument
specializes the two-step induction in RPH.Examples.integral_trace and
RPH.Examples.even_trace_floor (Y. Odagiri, rounded-powers-hilbert). -/

public section

namespace TailProof

theorem gamma_eq_golden_sq : γ = Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq]
  unfold γ Real.goldenRatio
  ring

theorem gamma_gt_one : 1 < γ := by
  unfold γ
  linarith [Real.sqrt_nonneg 5]

theorem gamma_pos : 0 < γ := lt_trans zero_lt_one gamma_gt_one

theorem alpha_pos : 0 < α := inv_pos.mpr gamma_pos

theorem alpha_lt_one : α < 1 := inv_lt_one_of_one_lt₀ gamma_gt_one

theorem gamma_mul_alpha : γ * α = 1 := mul_inv_cancel₀ gamma_pos.ne'

theorem gamma_add_alpha : γ + α = 3 := by
  have h : γ ^ 2 - 3 * γ + 1 = 0 := by
    unfold γ
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  apply mul_left_cancel₀ gamma_pos.ne'
  rw [mul_add, gamma_mul_alpha]
  linarith

theorem gamma_quadratic : γ ^ 2 = 3 * γ - 1 := by
  nlinarith [gamma_add_alpha, gamma_mul_alpha]

theorem alpha_quadratic : α ^ 2 = 3 * α - 1 := by
  nlinarith [gamma_add_alpha, gamma_mul_alpha]

open Polynomial in
theorem quadratic_integral {x : ℂ} (hx : x ^ 2 = 3 * x - 1) : IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 2 + (1 - C 3 * Polynomial.X), monic_X_pow_add ?_, ?_⟩
  · compute_degree!
  · simp [hx]

theorem gamma_integral : IsIntegral ℤ (γ : ℂ) := by
  apply quadratic_integral
  exact_mod_cast gamma_quadratic

theorem alpha_integral : IsIntegral ℤ (α : ℂ) := by
  apply quadratic_integral
  exact_mod_cast alpha_quadratic

theorem gamma_mem : (γ : ℂ) ∈ k := mem_algebraicClosure_iff'.mpr gamma_integral.tower_top

theorem alpha_mem : (α : ℂ) ∈ k := mem_algebraicClosure_iff'.mpr alpha_integral.tower_top

theorem trace_recurrence (m : ℕ) :
    γ ^ (m+2) + α ^ (m+2) =
      3 * (γ ^ (m+1) + α ^ (m+1)) - (γ ^ m + α ^ m) := by
  rw [pow_add, pow_add, gamma_quadratic, alpha_quadratic, pow_succ, pow_succ]
  ring

theorem trace_integer (m : ℕ) : ∃ b : ℤ, γ ^ m + α ^ m = b := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨2, by norm_num⟩
  | one => exact ⟨3, by simpa using gamma_add_alpha⟩
  | more m h₀ h₁ =>
    obtain ⟨b, hb⟩ := h₀
    obtain ⟨c, hc⟩ := h₁
    exact ⟨3*c - b, by rw [trace_recurrence, hb, hc]; push_cast; rfl⟩

variable {m : ℕ}

theorem B_eq (hm : 0 < m) : (B m : ℝ) = γ ^ m + α ^ m - 1 := by
  obtain ⟨b, hb⟩ := trace_integer m
  have h : B m = b - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · linarith [pow_lt_one₀ alpha_pos.le alpha_lt_one hm.ne']
    · linarith [pow_pos alpha_pos m]
  rw [h, hb]
  push_cast
  rfl

theorem a_mem (m : ℕ) : (a m : ℂ) ∈ k := by
  rw [a, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow]
  exact k.div_mem (k.intCast_mem _) (k.pow_mem gamma_mem m)

theorem a_eq (hm : 0 < m) : a m = 1 - α ^ m + (α ^ m)^2 := by
  have h : γ ^ m * α ^ m = 1 := by rw [← mul_pow, gamma_mul_alpha, one_pow]
  rw [a, B_eq hm, div_eq_mul_inv, ← inv_pow, ← show α = γ⁻¹ from rfl]
  linarith

theorem a_pos (hm : 0 < m) : 0 < a m := by
  rw [a_eq hm]
  nlinarith [sq_nonneg (α ^ m - 1/2)]

theorem a_lt_one (hm : 0 < m) : a m < 1 := by
  rw [a_eq hm]
  have h := pow_lt_one₀ alpha_pos.le alpha_lt_one hm.ne'
  nlinarith [mul_lt_mul_of_pos_left h (pow_pos alpha_pos m)]

theorem one_sub_a_le (hm : 0 < m) : 1 - a m ≤ α ^ m := by
  rw [a_eq hm]
  linarith [sq_nonneg (α ^ m)]

theorem B_pos (hm : 0 < m) : 0 < B m := by
  have ha := a_pos hm
  rw [a, lt_div_iff₀ (pow_pos gamma_pos _), zero_mul] at ha
  exact_mod_cast ha

theorem row_strictMono (hm : 0 < m) : StrictMono (fun j : ℕ => m * 5 ^ j) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (pow_right_strictMono₀ (by decide : 1 < (5 : ℕ)) hij) hm

theorem summable_error (hm : 0 < m) : Summable (fun j : ℕ => 1 - a (m * 5 ^ j)) := by
  have h := (summable_geometric_of_lt_one alpha_pos.le alpha_lt_one).comp_injective
    (row_strictMono hm).injective
  exact Summable.of_nonneg_of_le (fun j => sub_nonneg.mpr (a_lt_one (by positivity)).le)
    (fun j => one_sub_a_le (by positivity)) h

theorem summable_log (hm : 0 < m) : Summable (fun j : ℕ => Real.log (a (m * 5 ^ j))) := by
  simpa using Real.summable_log_one_add_of_summable (summable_error hm).neg

theorem summable_abs_log (hm : 0 < m) :
    Summable (fun j : ℕ => |Real.log (a (m * 5 ^ j))|) := (summable_log hm).abs

theorem M_hasProd (hm : 0 < m) : HasProd (fun j : ℕ => a (m * 5 ^ j)) (M m) := by
  exact (Real.multipliable_of_summable_log
    (fun j => a_pos (show 0 < m * 5 ^ j by positivity)) (summable_log hm)).hasProd

theorem M_pos (hm : 0 < m) : 0 < M m := by
  rw [M, ← Real.rexp_tsum_eq_tprod (fun j => a_pos (by positivity)) (summable_log hm)]
  exact Real.exp_pos _

theorem tail (hm : 0 < m) (n : ℕ) :
    M m = (∏ j ∈ Finset.range n, a (m * 5 ^ j)) * M (m * 5 ^ n) := by
  have h : ∀ j : ℕ, m * 5 ^ (j+n) = m * 5 ^ n * 5 ^ j := by
    intro j
    rw [add_comm, pow_add, mul_assoc]
  have ht : Multipliable (fun j : ℕ => a (m * 5 ^ (j+n))) := by
    simp_rw [h]
    exact (M_hasProd (by positivity)).multipliable
  have he := Multipliable.prod_mul_tprod_nat_mul' (f := fun j => a (m * 5 ^ j)) (k := n) ht
  simp_rw [h] at he
  exact he.symm

theorem M_step (hm : 0 < m) : M m = a m * M (m * 5) := by
  simpa using tail hm 1

theorem X_tail (d : J) (r : ℕ) :
    X d r = M d.val * ∏ j ∈ Finset.range r, (a (d.val * 5 ^ j))⁻¹ := by
  have hd := d.property.1
  have h : 0 < ∏ j ∈ Finset.range r, a (d.val * 5 ^ j) :=
    Finset.prod_pos fun _ _ => a_pos (by positivity)
  rw [tail hd r, Finset.prod_inv_distrib, mul_comm _ (M _), mul_assoc,
    mul_inv_cancel₀ h.ne', mul_one]
  rfl

theorem X_eq_mul (d : J) (r : ℕ) :
    ∃ c : k, c ≠ 0 ∧ (X d r : ℂ) = (M d.val : ℂ) * (c : ℂ) := by
  let c := ∏ j ∈ Finset.range r, (a (d.val * 5 ^ j) : ℂ)⁻¹
  have hc : c ∈ k := k.prod_mem fun _ _ => k.inv_mem (a_mem _)
  refine ⟨⟨c, hc⟩, ?_, ?_⟩
  · have hd := d.property.1
    have h : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (a_pos (by positivity)).ne')
    exact fun e => h (congrArg Subtype.val e)
  · simp [X_tail, c]

theorem Y_diff (d : J) (r : ℕ) :
    Y d r - Y d (r+1) = Real.log (a (d.val * 5 ^ r)) := by
  have hd := d.property.1
  have h : 0 < d.val * 5 ^ r := by positivity
  rw [Y, Y, X, X, pow_succ, ← mul_assoc, M_step h,
    Real.log_mul (a_pos h).ne' (M_pos (by positivity)).ne', add_sub_cancel_right]

end TailProof

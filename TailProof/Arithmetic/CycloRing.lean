module

public import TailProof.Arithmetic.CycloEstimate

/-! Work over the integral quadratic order with generator satisfying
`g² = 3g − 1`. Evaluation at the two real roots detects integer constants. -/

@[expose] public noncomputable section

namespace TailProof

open Polynomial

abbrev Quad := QuadraticAlgebra ℤ (-1) 3

def gen : Quad := QuadraticAlgebra.omega

def quadEval {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 3 * x - 1) :
    Quad →+* R :=
  (QuadraticAlgebra.lift (a := (-1 : ℤ)) (b := 3) ⟨x, by
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    linear_combination hx⟩).toRingHom

theorem quadEval_apply {R : Type*} [CommRing R] {x : R} {hx : x ^ 2 = 3 * x - 1}
    (q : Quad) : quadEval x hx q = q.re + (q.im : R) * x := by
  change q.re • (1 : R) + q.im • x = _
  simp only [zsmul_eq_mul, mul_one]

@[simp] theorem quadEval_gen {R : Type*} [CommRing R] {x : R} {hx : x ^ 2 = 3 * x - 1} :
    quadEval x hx gen = x := by simp [quadEval_apply, gen]

theorem quadEval_cyclotomic {R : Type*} [CommRing R] {x : R} {hx : x ^ 2 = 3 * x - 1}
    (n : ℕ) :
    quadEval x hx (eval gen (cyclotomic n Quad)) = eval x (cyclotomic n R) := by
  rw [← cyclotomic.eval_apply, quadEval_gen]

theorem quad_integer {q : Quad}
    (he : quadEval γ gamma_quadratic q = quadEval α alpha_quadratic q) :
    (q.re : Quad) = q := by
  simp only [quadEval_apply] at he
  have hne : γ ≠ α := (lt_trans alpha_lt_one gamma_gt_one).ne'
  have hi : (q.im : ℝ) = 0 :=
    (mul_eq_zero.mp (show (q.im : ℝ) * (γ - α) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr hne)
  have hi' : q.im = 0 := by exact_mod_cast hi
  ext <;> simp [hi']

theorem gen_unit : gen * (3 - gen) = 1 := by
  ext <;> rfl

theorem B_quad (m : ℕ) (hm : 0 < m) : (B m : Quad) = gen ^ m + (3 - gen) ^ m - 1 := by
  let q := gen ^ m + (3 - gen) ^ m - 1
  have hγ : quadEval γ gamma_quadratic q = (B m : ℝ) := by
    have h : 3 - γ = α := by linarith [gamma_add_alpha]
    simp [q, map_ofNat, h, B_eq hm]
  have hα : quadEval α alpha_quadratic q = (B m : ℝ) := by
    have h : 3 - α = γ := by linarith [gamma_add_alpha]
    simp [q, map_ofNat, h, B_eq hm, add_comm]
  have e := quad_integer (hγ.trans hα.symm)
  have hq : q.re = B m := by
    rw [← e, map_intCast] at hγ
    exact_mod_cast hγ
  exact hq ▸ e

/-- The integer obtained by normalizing the cyclotomic value. -/
def cycloInt (n : ℕ) : ℤ :=
  ((3 - gen) ^ (n.totient / 2) * eval gen (cyclotomic n Quad)).re

theorem cycloInt_quad {n : ℕ} (hn : 2 < n) :
    (cycloInt n : Quad) = (3 - gen) ^ (n.totient / 2) * eval gen (cyclotomic n Quad) := by
  apply quad_integer
  have h : 3 - γ = α := by linarith [gamma_add_alpha]
  have h' : 3 - α = γ := by linarith [gamma_add_alpha]
  simp only [map_mul, map_pow, map_sub, map_ofNat, quadEval_gen, quadEval_cyclotomic, h, h']
  rw [← cycloFactor_reciprocal n (by omega), cycloFactor, ← mul_assoc]
  have he : n.totient = n.totient / 2 + n.totient / 2 := by
    obtain ⟨a, ha⟩ := Nat.totient_even hn
    omega
  have hpow : α ^ n.totient = α ^ (n.totient / 2) * α ^ (n.totient / 2) := by
    rw [← pow_add, ← he]
  rw [hpow, ← mul_assoc, ← mul_pow, gamma_mul_alpha, one_pow, one_mul]

theorem cycloInt_mul {n : ℕ} (hn : 2 < n) :
    gen ^ (n.totient / 2) * cycloInt n = eval gen (cyclotomic n Quad) := by
  rw [cycloInt_quad hn, ← mul_assoc, ← mul_pow, gen_unit, one_pow, one_mul]

theorem cycloInt_real {n : ℕ} (hn : 2 < n) :
    (cycloInt n : ℝ) = Real.goldenRatio ^ n.totient * cycloFactor n := by
  have h := congrArg (quadEval α alpha_quadratic) (cycloInt_quad hn)
  have h' : 3 - α = γ := by linarith [gamma_add_alpha]
  simp only [map_intCast, map_mul, map_pow, map_sub, map_ofNat, quadEval_gen,
    quadEval_cyclotomic, h'] at h
  have he : 2 * (n.totient / 2) = n.totient := by
    obtain ⟨a, ha⟩ := Nat.totient_even hn
    omega
  rw [h, gamma_eq_golden_sq, ← pow_mul, he, cycloFactor_reciprocal n (by omega)]

theorem cycloInt_lower (m : ℕ) (hm : 3 ≤ m) :
    ((6 * m).totient : ℤ) + 1 < cycloInt (6 * m) := by
  have hg := golden_bound _ (totient_six_mul m hm)
  have h : (((6 * m).totient : ℕ) : ℝ) + 1 < (cycloInt (6 * m) : ℝ) := by
    rw [cycloInt_real (by omega)]
    exact hg.trans_le (mul_le_mul_of_nonneg_left (cycloFactor_lower _ (by omega))
      (pow_pos Real.goldenRatio_pos _).le)
  exact_mod_cast h

end TailProof

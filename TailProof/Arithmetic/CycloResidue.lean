module

public import TailProof.Arithmetic.CycloRing

/-! Reduction in characteristic `p`. We work with both roots of the quadratic.
A double root would force characteristic five and order dividing two. -/

public section

namespace TailProof

open Polynomial

variable {F : Type*} [Field F]

theorem quadratic_root (F : Type*) [Field F] [IsAlgClosed F] :
    ∃ x : F, x ^ 2 = 3 * x - 1 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - C 3 * Polynomial.X + 1 : F[X]) (by
      have h : (Polynomial.X ^ 2 - C 3 * Polynomial.X + 1 : F[X]).degree = 2 := by compute_degree!
      rw [h]
      norm_num)
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
  exact ⟨x, by linear_combination hx⟩

theorem quad_root_unit {x : F} (hx : x ^ 2 = 3 * x - 1) : x * (3 - x) = 1 := by
  linear_combination -hx

theorem other_quad_root {x : F} (hx : x ^ 2 = 3 * x - 1) :
    (3 - x) ^ 2 = 3 * (3 - x) - 1 := by
  linear_combination hx

theorem rootB {x : F} (hx : x ^ 2 = 3 * x - 1) (m : ℕ) (hm : 0 < m) :
    (B m : F) = x ^ m + (3 - x) ^ m - 1 := by
  simpa only [map_intCast, map_add, map_sub, map_pow, map_one, map_ofNat, quadEval_gen]
    using congrArg (quadEval x hx) (B_quad m hm)

theorem rootB_mul {x : F} (hx : x ^ 2 = 3 * x - 1) (m : ℕ) (hm : 0 < m) :
    x ^ m * (B m : F) = (x ^ m) ^ 2 - x ^ m + 1 := by
  have hu : x ^ m * (3 - x) ^ m = 1 := by rw [← mul_pow, quad_root_unit hx, one_pow]
  rw [rootB hx m hm]
  linear_combination hu

variable {p n : ℕ}

theorem cyclo_reduces [CharP F p] {x : F} (hx : x ^ 2 = 3 * x - 1)
    (hn : 2 < n) (hd : p ∣ (cycloInt n).natAbs) : (cyclotomic n F).IsRoot x := by
  have hz := (CharP.intCast_eq_zero_iff F p _).mpr (Int.natCast_dvd.mpr hd)
  have e := congrArg (quadEval x hx) (cycloInt_mul hn)
  rw [map_mul, map_intCast, hz, mul_zero, quadEval_cyclotomic] at e
  exact e.symm

theorem cyclo_order [Fact p.Prime] [CharP F p] {x : F} (hx : x ^ 2 = 3 * x - 1)
    (hn : 2 < n) (hd : p ∣ (cycloInt n).natAbs) :
    IsPrimitiveRoot x (n / p ^ n.factorization p) := by
  have hne := Nat.not_dvd_ordCompl (Fact.out : p.Prime) (show n ≠ 0 by omega)
  let : NeZero ((n / p ^ n.factorization p : ℕ) : F) :=
    ⟨fun e => hne ((CharP.cast_eq_zero_iff F p _).mp e)⟩
  apply (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := p)
    (k := n.factorization p)).mp
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  exact cyclo_reduces hx hn hd

theorem order_divides_pm [Fact p.Prime] [CharP F p] {x : F} (hx : x ^ 2 = 3 * x - 1)
    {l : ℕ} (ho : IsPrimitiveRoot x l) : l ∣ p - 1 ∨ l ∣ p + 1 := by
  have hF := congrArg (frobenius F p) hx
  simp only [map_pow, map_sub, map_one, map_mul, map_ofNat, frobenius_def] at hF
  have he : (x ^ p - x) * (x ^ p - (3 - x)) = 0 := by linear_combination hF - hx
  rcases mul_eq_zero.mp he with h | h
  · left
    apply (ho.pow_eq_one_iff_dvd _).mp
    have hne : x ≠ 0 := left_ne_zero_of_mul_eq_one (quad_root_unit hx)
    have hp := (Fact.out : p.Prime).two_le
    apply mul_right_cancel₀ hne
    rw [← pow_succ, show p - 1 + 1 = p by omega, one_mul, sub_eq_zero.mp h]
  · right
    apply (ho.pow_eq_one_iff_dvd _).mp
    rw [pow_succ, sub_eq_zero.mp h, mul_comm, quad_root_unit hx]

theorem cyclo_order_divides_pm (hp : p.Prime) (hn : 2 < n)
    (hd : p ∣ (cycloInt n).natAbs) :
    n / p ^ n.factorization p ∣ p - 1 ∨ n / p ^ n.factorization p ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := quadratic_root (AlgebraicClosure (ZMod p))
  exact order_divides_pm hx (cyclo_order hx hn hd)

theorem cyclo_not_five (hn : 2 < n) (h3 : 3 ∣ n) :
    ¬5 ∣ (cycloInt n).natAbs := by
  intro hd
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hx : (-1 : ZMod 5) ^ 2 = 3 * (-1) - 1 := by decide
  have ho := cyclo_order hx hn hd
  have h := ho.dvd_of_pow_eq_one 2 (by norm_num)
  exact (by decide : ¬3 ∣ 2) ((Nat.dvd_ordCompl_of_dvd_not_dvd h3 (by decide : ¬5 ∣ 3)).trans h)

theorem distinct_quad_roots [CharP F p] (hp : p.Prime) (h5 : p ≠ 5)
    {x : F} (hx : x ^ 2 = 3 * x - 1) : x ≠ 3 - x := by
  intro he
  have hz : (5 : F) = 0 := by linear_combination (2 * x - 3) * he - 4 * hx
  have hd : p ∣ 5 := (CharP.cast_eq_zero_iff F p 5).mp (by simpa using hz)
  exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)

theorem quad_dvd_of_roots (p : ℕ) [CharP F p]
    {x : F} (hx : x ^ 2 = 3 * x - 1) (hne : x ≠ 3 - x)
    {q : Quad} (h : quadEval x hx q = 0) (h' : quadEval (3 - x) (other_quad_root hx) q = 0) :
    (p : Quad) ∣ q := by
  rw [quadEval_apply] at h h'
  have him : (q.im : F) = 0 :=
    (mul_eq_zero.mp (show (q.im : F) * (x - (3 - x)) = 0 by linear_combination h - h')).resolve_right
      (sub_ne_zero.mpr hne)
  have hre : (q.re : F) = 0 := by simpa [him] using h
  rw [← Int.cast_natCast]
  exact QuadraticAlgebra.algebraMap_dvd_iff.mpr
    ⟨(CharP.intCast_eq_zero_iff F p _).mp hre, (CharP.intCast_eq_zero_iff F p _).mp him⟩

/-- Reduction in the entire quadratic order, including the split case. -/
theorem gen_pow_congr_one (hp : p.Prime) (hn : 2 < n) (h3 : 3 ∣ n)
    (hd : p ∣ (cycloInt n).natAbs) :
    (p : Quad) ∣ gen ^ (n / p ^ n.factorization p) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h5 : p ≠ 5 := fun he => cyclo_not_five hn h3 (he ▸ hd)
  obtain ⟨x, hx⟩ := quadratic_root (AlgebraicClosure (ZMod p))
  apply quad_dvd_of_roots p hx (distinct_quad_roots hp h5 hx)
  · rw [map_sub, map_pow, quadEval_gen, map_one, (cyclo_order hx hn hd).pow_eq_one, sub_self]
  · rw [map_sub, map_pow, quadEval_gen, map_one,
      (cyclo_order (other_quad_root hx) hn hd).pow_eq_one, sub_self]

end TailProof

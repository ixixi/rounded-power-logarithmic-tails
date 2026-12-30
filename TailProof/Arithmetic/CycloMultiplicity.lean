module

public import TailProof.Arithmetic.CycloOrder

/-! Multiplicity at primes dividing the index. In the quadratic order we use
congruences modulo the integer prime squared, without passing to valuations. -/

public section

namespace TailProof

open Polynomial Finset

variable {p n : ℕ}

/-- A first-order expansion modulo the square of the step. -/
theorem pow_first_order {R : Type*} [CommRing R] (t : R) (j : ℕ) :
    t ^ 2 ∣ (1 + t) ^ j - (1 + j * t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * (1 + t) + j, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (1 + t) * hr

theorem geom_congr_prime_odd {R : Type*} [CommRing R] (hp : p.Prime) (h2 : p ≠ 2)
    {w : R} (hw : (p : R) ∣ w - 1) :
    (p : R) ^ 2 ∣ (∑ j ∈ range p, w ^ j) - p := by
  have hsum : p ∣ ∑ j ∈ range p, j := by
    have hd : p ∣ (∑ j ∈ range p, j) * 2 := by rw [sum_range_id_mul_two]; exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp hd).resolve_right (fun he =>
      h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he))
  have hdiv : (p : R) ∣ ∑ j ∈ range p, (j : R) := by
    rw [← Nat.cast_sum]
    exact map_dvd (Nat.castRingHom R) hsum
  have hs : (p : R) ^ 2 ∣ ∑ j ∈ range p, (w ^ j - (1 + j * (w - 1))) := by
    apply dvd_sum
    intro j _
    simpa only [add_sub_cancel] using (pow_dvd_pow_of_dvd hw 2).trans (pow_first_order (w - 1) j)
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← sum_mul] at hs
  have hm : (p : R) ^ 2 ∣ (∑ j ∈ range p, (j : R)) * (w - 1) := by
    rw [sq]
    exact mul_dvd_mul hdiv hw
  convert dvd_add hs hm using 1
  ring

theorem geom_congr_prime_two {R : Type*} [CommRing R] {x : R}
    (hx : (2 : R) ∣ x - 1) {r : ℕ} (hr : 2 ∣ r) :
    (2 : R) ^ 2 ∣ (∑ j ∈ range 2, (x ^ r) ^ j) - 2 := by
  have hx' : (2 : R) ∣ x + 1 := by
    convert dvd_add hx (dvd_refl (2 : R)) using 1
    ring
  have hs : (2 : R) ^ 2 ∣ x ^ 2 - 1 := by
    rw [sq, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    exact mul_dvd_mul hx hx'
  convert hs.trans (dvd_pow_sub_one_of_dvd hr) using 1
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one]
  ring

theorem quad_int_dvd_iff {u v : ℤ} : (u : Quad) ∣ (v : Quad) ↔ u ∣ v :=
  QuadraticAlgebra.algebraMap_dvd_iff_dvd

theorem quad_prime_square_not_dvd (hp : p.Prime) : ¬(p : Quad) ^ 2 ∣ p := by
  intro h
  have hh : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) :=
    quad_int_dvd_iff.mp (by push_cast; exact h)
  have h' := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp hh)
  nlinarith [hp.two_le]

/-- Passing from a cyclotomic factor of X^n−1 to a factor of the geometric sum. -/
theorem cycloInt_dvd_geom {d : ℕ} (hp : 1 < p) (hd : 0 < d) (he : n = d * p)
    (hn : 2 < n) : (cycloInt n : Quad) ∣ ∑ j ∈ range p, (gen ^ d) ^ j := by
  have hdiv : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨he ▸ dvd_mul_right d p, by rw [he]; exact lt_mul_of_one_lt_right hd hp⟩
  have hx : (Polynomial.X : ℤ[X]) ^ d - 1 ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hd (1 : ℤ)
  have hf : cyclotomic n ℤ ∣ ∑ j ∈ range p, ((Polynomial.X : ℤ[X]) ^ d) ^ j := by
    apply (mul_dvd_mul_iff_left hx).mp
    rw [mul_geom_sum, ← pow_mul, ← he]
    exact X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hdiv
  let f := eval₂RingHom (Int.castRingHom Quad) gen
  have heval : f (cyclotomic n ℤ) = eval gen (cyclotomic n Quad) := by
    rw [← map_cyclotomic_int n Quad, eval_map]
    rfl
  have hx' : f Polynomial.X = gen := eval₂_X _ _
  have h := map_dvd f hf
  simp only [heval, map_sum, map_pow, hx'] at h
  rw [← cycloInt_mul hn] at h
  exact (dvd_mul_left _ _).trans h

theorem exceptional_square_free (hp : p.Prime) (hn : 18 ≤ n) (h3 : 3 ∣ n)
    (hd : p ∣ (cycloInt n).natAbs) (hpn : p ∣ n) :
    ¬p ^ 2 ∣ (cycloInt n).natAbs := by
  let l := n / p ^ n.factorization p
  let r := p ^ (n.factorization p - 1)
  have hl : 0 < l := Nat.ordCompl_pos _ (by omega)
  have hr : 0 < r := pow_pos hp.pos _
  have he : n = l * r * p := by
    have ha := hp.factorization_pos_of_dvd (by omega) hpn
    rw [mul_assoc, show r * p = p ^ n.factorization p by
      unfold r
      rw [← pow_succ, Nat.sub_add_cancel ha], mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hu : (p : Quad) ∣ gen ^ l - 1 := gen_pow_congr_one hp (by omega) h3 hd
  have hcong : (p : Quad) ^ 2 ∣ (∑ j ∈ range p, (gen ^ (l * r)) ^ j) - p := by
    rw [pow_mul]
    by_cases h2 : p = 2
    · subst p
      have ha := (even_exception_shape hn h3 hd).2
      have hr2 : 2 ∣ r := dvd_pow_self 2 (by omega : n.factorization 2 - 1 ≠ 0)
      push_cast at hu ⊢
      exact geom_congr_prime_two hu hr2
    · exact geom_congr_prime_odd hp h2 (hu.trans (sub_one_dvd_pow_sub_one _ _))
  intro h2
  have h2' : (p : Quad) ^ 2 ∣ (cycloInt n : Quad) := by
    have := quad_int_dvd_iff.mpr (Int.natCast_dvd.mpr h2)
    push_cast at this
    exact this
  have hg := h2'.trans (cycloInt_dvd_geom hp.one_lt (mul_pos hl hr) he (by omega))
  apply quad_prime_square_not_dvd hp
  simpa using dvd_sub hg hcong

end TailProof

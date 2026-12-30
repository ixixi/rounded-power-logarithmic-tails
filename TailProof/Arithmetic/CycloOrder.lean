module

public import TailProof.Arithmetic.CycloResidue

/-! Exceptional prime divisors and the first occurrence of any nonexceptional prime. -/

public section

namespace TailProof

open Polynomial

variable {p q n m : ℕ}

/-- The only possible indices divisible by an exceptional factor two. -/
theorem even_exception_shape (hn : 18 ≤ n) (h3 : 3 ∣ n)
    (hd : 2 ∣ (cycloInt n).natAbs) :
    n / 2 ^ n.factorization 2 = 3 ∧ 3 ≤ n.factorization 2 := by
  have hv := cyclo_order_divides_pm Nat.prime_two (show 2 < n by omega) hd
  have h3' := Nat.dvd_ordCompl_of_dvd_not_dvd h3 (by decide : ¬2 ∣ 3)
  have he : n / 2 ^ n.factorization 2 = 3 := by
    refine Nat.dvd_antisymm ?_ h3'
    rcases hv with h | h
    · exact h.trans (by decide)
    · exact h
  have hi := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [he] at hi
  refine ⟨he, ?_⟩
  by_contra! ha
  have hlim : 2 ^ n.factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem even_exception_excludes_three (hn : 18 ≤ n) (h3 : 3 ∣ n)
    (hd : 2 ∣ (cycloInt n).natAbs) : ¬3 ∣ (cycloInt n).natAbs := by
  intro h
  obtain ⟨he, ha⟩ := even_exception_shape hn h3 hd
  have hi := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [he] at hi
  have hdiv : 2 ^ n.factorization 2 ∣ n := ⟨3, hi.symm⟩
  have h3' := Nat.dvd_ordCompl_of_dvd_not_dvd hdiv
    (show ¬3 ∣ 2 ^ n.factorization 2 from fun hd =>
      (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  have hlim : 2 ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) ha
  rcases cyclo_order_divides_pm Nat.prime_three (show 2 < n by omega) h with h' | h'
  · have := Nat.le_of_dvd (by decide : 0 < 3 - 1) (h3'.trans h')
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3 + 1) (h3'.trans h')
    omega

theorem no_larger_exception (hn : 18 ≤ n) (h3 : 3 ∣ n) (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ (cycloInt n).natAbs) (hdq : q ∣ (cycloInt n).natAbs)
    (hqn : q ∣ n) (hlt : p < q) : False := by
  have hq' := Nat.dvd_ordCompl_of_dvd_not_dvd hqn
    (show ¬p ∣ q from fun he => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp he))
  have h2 := hp.two_le
  have he : q = p + 1 := by
    rcases cyclo_order_divides_pm hp (show 2 < n by omega) hdp with h | h
    · have := Nat.le_of_dvd (show 0 < p - 1 by omega) (hq'.trans h)
      omega
    · have := Nat.le_of_dvd (show 0 < p + 1 by omega) (hq'.trans h)
      omega
  by_cases hp2 : p = 2
  · subst p
    subst q
    exact even_exception_excludes_three hn h3 hdp hdq
  · obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    omega

/-- At most one prime can divide both the normalized cyclotomic integer and the index. -/
theorem exceptional_unique (hn : 18 ≤ n) (h3 : 3 ∣ n) (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ (cycloInt n).natAbs) (hdq : q ∣ (cycloInt n).natAbs)
    (hpn : p ∣ n) (hqn : q ∣ n) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact (no_larger_exception hn h3 hp hq hdp hdq hqn h).elim
  · exact h
  · exact (no_larger_exception hn h3 hq hp hdq hdp hpn h).elim

theorem cyclo_prime_first (hm : 0 < m) (hp : p.Prime)
    (hd : p ∣ (cycloInt (6 * m)).natAbs) (hne : ¬p ∣ 6 * m) :
    p ∣ (B m).natAbs ∧ ∀ j : ℕ, 0 < j → p ∣ (B j).natAbs → m ∣ j := by
  let : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨x, hx⟩ := quadratic_root F
  let : NeZero ((6 * m : ℕ) : F) :=
    ⟨fun h => hne ((CharP.cast_eq_zero_iff F p _).mp h)⟩
  have ho : IsPrimitiveRoot x (6 * m) :=
    isRoot_cyclotomic_iff.mp (cyclo_reduces hx (by omega) hd)
  constructor
  · have hr := IsPrimitiveRoot.pow (show 0 < 6 * m by omega) ho (Nat.mul_comm 6 m)
    have he := hr.isRoot_cyclotomic (by decide)
    rw [IsRoot.def, cyclotomic_six, eval_add, eval_sub, eval_pow, eval_X, eval_one,
      ← rootB_mul hx m hm] at he
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one (quad_root_unit hx)
    exact Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff F p _).mp
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx0)))
  · intro j hj hjp
    have h0 := (CharP.intCast_eq_zero_iff F p _).mpr (Int.natCast_dvd.mpr hjp)
    have he := (rootB_mul hx j hj).symm
    rw [h0, mul_zero] at he
    have he' : (x ^ j) ^ 3 = -1 := by linear_combination (x ^ j + 1) * he
    have h6 : x ^ (6 * j) = 1 := by
      rw [mul_comm, pow_mul, show (6 : ℕ) = 3 * 2 by decide, pow_mul, he']
      norm_num
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6) (ho.dvd_of_pow_eq_one _ h6)

end TailProof

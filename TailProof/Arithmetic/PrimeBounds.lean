module

public import TailProof.Arithmetic.CycloResidue

/-! Bounds for the reciprocal unit, the totient at even indices, and the
prime factors of an index with an odd exceptional prime. -/

public section

namespace TailProof

theorem alpha_lt_half : α < (1 / 2 : ℝ) := by
  have h := gamma_add_alpha
  unfold γ at h
  have : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- The lower bound is attained when `q = 2`. -/
theorem totient_twelve_mul {q : ℕ} (hq : q.Prime) : 8 ≤ (12 * q).totient := by
  rw [Nat.mul_comm]
  have := hq.two_le
  by_cases h : q ∣ 12
  · rw [Nat.totient_mul_of_prime_of_dvd hq h, show Nat.totient 12 = 4 by decide]
    omega
  · have hne : q ≠ 2 := by rintro rfl; exact h (by decide)
    rw [Nat.totient_mul_of_prime_of_not_dvd hq h, show Nat.totient 12 = 4 by decide]
    omega

/-- For even `m ≥ 3`, a prime divisor of `m / 2` gives a divisor of the totient. -/
theorem even_totient_witness {m : ℕ} (hm : 3 ≤ m) (he : Even m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m / 2 ∧
      (12 * q).totient ∣ (6 * m).totient ∧ 8 ≤ (12 * q).totient := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show m / 2 ≠ 1 by omega)
  have hdiv : 12 * q ∣ 6 * m := by
    rw [show 6 * m = 12 * (m / 2) by omega]
    exact Nat.mul_dvd_mul_left 12 hd
  exact ⟨q, hq, hd, Nat.totient_dvd_of_dvd hdiv, totient_twelve_mul hq⟩

theorem totient_six_mul_even {m : ℕ} (hm : 3 ≤ m) (he : Even m) :
    8 ≤ (6 * m).totient := by
  obtain ⟨_, _, _, hd, hl⟩ := even_totient_witness hm he
  exact hl.trans (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hd)

/-- Compare an odd exceptional prime with every prime factor of the index. -/
theorem odd_exception_largest {p n : ℕ} (hn : 2 < n) (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ (cycloInt n).natAbs) (hpn : p ∣ n) :
    IsGreatest {q : ℕ | q.Prime ∧ q ∣ n} p := by
  refine ⟨⟨hp, hpn⟩, ?_⟩
  rintro q ⟨hq, hqn⟩
  by_contra! hlt
  have hq' := Nat.dvd_ordCompl_of_dvd_not_dvd hqn
    (show ¬p ∣ q from fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have h2 := hp.two_le
  rcases cyclo_order_divides_pm hp hn hd with h | h
  · have := Nat.le_of_dvd (show 0 < p - 1 by omega) (hq'.trans h)
    omega
  · have := Nat.le_of_dvd (show 0 < p + 1 by omega) (hq'.trans h)
    obtain ⟨u, hu⟩ := ho
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    omega

end TailProof

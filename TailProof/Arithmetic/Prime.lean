module

public import TailProof.Arithmetic.CycloMultiplicity

/-! A new prime divisor for each positive term of the rounded-power sequence. -/

public section

namespace TailProof

theorem B_one : B 1 = 2 := by
  have h := B_eq (by decide : 0 < 1)
  rw [pow_one, pow_one, gamma_add_alpha] at h
  norm_num at h
  exact_mod_cast h

theorem B_two : B 2 = 6 := by
  have h := B_eq (by decide : 0 < 2)
  have he : (B 2 : ℝ) = 6 := by linarith [gamma_quadratic, alpha_quadratic, gamma_add_alpha]
  exact_mod_cast he

/-- The normalized value has a prime factor away from the index. -/
theorem cyclo_prime_outside (m : ℕ) (hm : 3 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (cycloInt (6 * m)).natAbs ∧ ¬p ∣ 6 * m := by
  let n := 6 * m
  let c := (cycloInt n).natAbs
  have hn : 18 ≤ n := by unfold n; omega
  have h3 : 3 ∣ n := (by decide : 3 ∣ 6).trans (dvd_mul_right 6 m)
  have hc : n.totient + 1 < c := by
    have h : (n.totient : ℤ) + 1 < cycloInt n := cycloInt_lower m hm
    unfold c
    omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  by_cases hpn : p ∣ n
  · have hlt := lt_of_le_of_lt (prime_le_totient_succ hp (by omega) hpn) hc
    obtain ⟨r, hr⟩ := hd
    have hd : p ∣ c := ⟨r, hr⟩
    have hr1 : r ≠ 1 := by intro he; rw [he, mul_one] at hr; omega
    obtain ⟨q, hq, hqr⟩ := Nat.exists_prime_and_dvd hr1
    have hqc : q ∣ c := by rw [hr]; exact dvd_mul_of_dvd_right hqr _
    refine ⟨q, hq, hqc, fun hqn => ?_⟩
    have he := exceptional_unique hn h3 hp hq hd hqc hpn hqn
    apply exceptional_square_free hp hn h3 hd hpn
    change p ^ 2 ∣ c
    rw [hr, sq]
    exact mul_dvd_mul (dvd_refl p) (he.symm ▸ hqr)
  · exact ⟨p, hp, hd, hpn⟩

/-- Every positive term has a prime divisor absent from all earlier positive terms. -/
theorem newPrime (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (B m).natAbs ∧
      ∀ j : ℕ, 0 < j → j < m → ¬p ∣ (B j).natAbs := by
  by_cases h1 : m = 1
  · subst m
    refine ⟨2, Nat.prime_two, by rw [B_one]; decide, ?_⟩
    intro j hj hjm
    omega
  by_cases h2 : m = 2
  · subst m
    refine ⟨3, Nat.prime_three, by rw [B_two]; decide, ?_⟩
    intro j hj hjm
    rw [show j = 1 by omega, B_one]
    decide
  obtain ⟨p, hp, hd, hn⟩ := cyclo_prime_outside m (by omega)
  obtain ⟨hB, hfirst⟩ := cyclo_prime_first hm hp hd hn
  exact ⟨p, hp, hB, fun j hj hjm hjp => hjm.not_ge (Nat.le_of_dvd hj (hfirst j hj hjp))⟩

end TailProof

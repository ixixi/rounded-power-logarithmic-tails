module

public import TailProof.Arithmetic.DiffK

/-! A simultaneous choice of distinct new primes with a quantitative lower bound. -/

@[expose] public noncomputable section

namespace TailProof

theorem exists_factor_prime (m : PositiveIndex) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (B m.val).natAbs ∧
      (∀ j : PositiveIndex, j.val < m.val → ¬p ∣ (B j.val).natAbs) ∧
      (m.val = 1 → p = 2) ∧ (m.val = 2 → p = 3) ∧
      (3 ≤ m.val → p ∣ (cycloInt (6 * m.val)).natAbs ∧ ¬p ∣ 6 * m.val) := by
  have hm := m.property
  by_cases h1 : m.val = 1
  · refine ⟨2, Nat.prime_two, by rw [h1, B_one]; decide, ?_, fun _ => rfl,
      by omega, by omega⟩
    intro j hj
    have := j.property
    omega
  by_cases h2 : m.val = 2
  · refine ⟨3, Nat.prime_three, by rw [h2, B_two]; decide, ?_, by omega, fun _ => rfl,
      by omega⟩
    intro j hj
    have := j.property
    rw [show j.val = 1 by omega, B_one]
    decide
  obtain ⟨p, hp, hd, hn⟩ := cyclo_prime_outside m.val (by omega)
  obtain ⟨hB, hfirst⟩ := cyclo_prime_first hm hp hd hn
  exact ⟨p, hp, hB, fun j hj h => hj.not_ge (Nat.le_of_dvd j.property
    (hfirst _ j.property h)), fun e => (h1 e).elim, fun e => (h2 e).elim, fun _ => ⟨hd, hn⟩⟩

def factorPrime (m : PositiveIndex) : ℕ := (exists_factor_prime m).choose

theorem factorPrime_prime (m : PositiveIndex) : (factorPrime m).Prime :=
  (exists_factor_prime m).choose_spec.1

theorem factorPrime_dvd (m : PositiveIndex) : factorPrime m ∣ (B m.val).natAbs :=
  (exists_factor_prime m).choose_spec.2.1

theorem factorPrime_fresh {j m : PositiveIndex} (h : j.val < m.val) :
    ¬factorPrime m ∣ (B j.val).natAbs :=
  (exists_factor_prime m).choose_spec.2.2.1 j h

theorem factorPrime_injective : Function.Injective factorPrime := by
  intro j m he
  rcases lt_trichotomy j.val m.val with h | h | h
  · exact (factorPrime_fresh h (he ▸ factorPrime_dvd j)).elim
  · exact Subtype.ext h
  · exact (factorPrime_fresh h (he.symm ▸ factorPrime_dvd m)).elim

theorem factorPrime_order {m : PositiveIndex} (hm : 3 ≤ m.val) :
    6 * m.val ∣ factorPrime m - 1 ∨ 6 * m.val ∣ factorPrime m + 1 := by
  obtain ⟨hd, hn⟩ : factorPrime m ∣ (cycloInt (6 * m.val)).natAbs ∧ ¬factorPrime m ∣ 6 * m.val :=
    (exists_factor_prime m).choose_spec.2.2.2.2.2 hm
  simpa only [Nat.factorization_eq_zero_of_not_dvd hn, pow_zero, Nat.div_one] using
    cyclo_order_divides_pm (factorPrime_prime m) (show 2 < 6 * m.val by omega) hd

theorem factorPrime_lower {m : PositiveIndex} (hm : 3 ≤ m.val) :
    6 * m.val - 1 ≤ factorPrime m := by
  have := (factorPrime_prime m).two_le
  rcases factorPrime_order hm with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

theorem factorPrime_ne_five (m : PositiveIndex) : factorPrime m ≠ 5 := by
  have hm := m.property
  have h : (m.val = 1 → factorPrime m = 2) ∧ (m.val = 2 → factorPrime m = 3) :=
    ⟨(exists_factor_prime m).choose_spec.2.2.2.1, (exists_factor_prime m).choose_spec.2.2.2.2.1⟩
  have := @factorPrime_lower m
  omega

end TailProof

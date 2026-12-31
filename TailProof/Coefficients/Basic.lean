module

public import TailProof.Coefficients.Primes
public import TailProof.Coefficients.Triangular
public import TailProof.Norm.Log
public import TailProof.Arithmetic.DiffPeriod

/-! Logarithmic coefficient fields for an arbitrary set of rows. -/

@[expose] public noncomputable section

namespace TailProof

open OAI.NumberTheory.Transcendence OrbitProof Set

/-- The linear form detecting the new prime of index `m`. -/
def factorVal (m : PositiveIndex) : algLogs →ₗ[ℚ] ℚ :=
  @logVal (factorPrime m) ⟨factorPrime_prime m⟩

def factorLog (m : PositiveIndex) : algLogs :=
  ⟨logFactor m, mem_algLogs.mpr (mem_algebraicClosure_iff.mp
    (exp_realLog_mem (a_pos m.property) (a_mem m.val)))⟩

theorem factorVal_apply (m j : PositiveIndex) :
    factorVal m (factorLog j) = (padicValNat (factorPrime m) (B j.val).natAbs : ℚ) := by
  let : Fact (factorPrime m).Prime := ⟨factorPrime_prime m⟩
  apply logVal_a (factorPrime m) (factorLog j) j.property
  change Complex.exp (Real.log (a j.val) : ℂ) = _
  rw [← Complex.ofReal_exp, Real.exp_log (a_pos j.property)]

theorem factorVal_zero {j m : PositiveIndex} (h : j.val < m.val) :
    factorVal m (factorLog j) = 0 := by
  rw [factorVal_apply, padicValNat.eq_zero_of_not_dvd (factorPrime_fresh h), Nat.cast_zero]

theorem factorVal_pos (m : PositiveIndex) : 0 < factorVal m (factorLog m) := by
  let : Fact (factorPrime m).Prime := ⟨factorPrime_prime m⟩
  rw [factorVal_apply, Nat.cast_pos]
  exact Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (Int.natAbs_ne_zero.mpr
    (B_pos m.property).ne')).mp (factorPrime_dvd m))

/-- Restrict the positive labels without replacing them by consecutive ranks. -/
def rowFactor {R : Set J} (p : R × ℕ) : PositiveIndex := rowIndex (p.1.val, p.2)

theorem rowFactor_injective (R : Set J) : Function.Injective (rowFactor (R := R)) := by
  intro p q hp
  have h : (p.1.val, p.2) = (q.1.val, q.2) := rowIndex_injective hp
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd : J × ℕ → ℕ) h)

def logSpace (R : Set J) (N : ℕ) : Submodule ℚ algLogs :=
  Triangular.cut (fun p : R × ℕ => (rowFactor p).val) (factorVal ∘ rowFactor) N

def logField (R : Set J) (N : ℕ) : IntermediateField k ℂ :=
  IntermediateField.adjoin k (algLogs.subtype '' (logSpace R N : Set algLogs))

def mixedField (R : Set J) (N : ℕ) : IntermediateField k ℂ :=
  orbitField ⊔ logField R N

theorem logField_mono (R : Set J) : Monotone (logField R) := by
  intro N T h
  apply IntermediateField.adjoin.mono
  exact image_mono (show logSpace R N ≤ logSpace R T from Triangular.cut_mono _ _ h)

theorem logField_le_period (R : Set J) (N : ℕ) : logField R N ≤ Curves.periodField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, _, rfl⟩
  exact Curves.log_mem_periodField (mem_algebraicClosure_iff.mpr (mem_algLogs.mp x.property))

theorem logSpace_mem {R : Set J} {N : ℕ} (z : algLogs) (hz : z ∈ logSpace R N) :
    (z : ℂ) ∈ logField R N :=
  IntermediateField.subset_adjoin k _ ⟨z, hz, rfl⟩

theorem logFactor_mem_logField (R : Set J) {N : ℕ} (j : PositiveIndex) (h : j.val < N) :
    logFactor j ∈ logField R N :=
  logSpace_mem (factorLog j) (fun _ hi => factorVal_zero (h.trans_le hi))

theorem unit_mem_logField (R : Set J) (N : ℕ) (z : ℂ)
    (hu : IsIntegral ℤ (Complex.exp z)) (hi : IsIntegral ℤ (Complex.exp z)⁻¹) :
    z ∈ logField R N := by
  let x : algLogs := ⟨z, mem_algLogs.mpr (IsIntegral.isAlgebraic hu.tower_top)⟩
  apply logSpace_mem x
  intro i _
  let : Fact (factorPrime (rowFactor i)).Prime := ⟨factorPrime_prime _⟩
  exact logVal_unit _ x hu hi

theorem log_gamma_mem_logField (R : Set J) (N : ℕ) :
    (Real.log γ : ℂ) ∈ logField R N := by
  apply unit_mem_logField
  · rw [← Complex.ofReal_exp, Real.exp_log gamma_pos]
    exact gamma_integral
  · rw [← Complex.ofReal_exp, Real.exp_log gamma_pos, ← Complex.ofReal_inv]
    exact alpha_integral

theorem pi_mem_logField (R : Set J) (N : ℕ) :
    (Real.pi : ℂ) ∈ logField R N := by
  have hi : Complex.I ∈ k := mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ)
  have hi' : Complex.I ∈ logField R N := (logField R N).algebraMap_mem ⟨_, hi⟩
  have hp := unit_mem_logField R N ((Real.pi : ℂ) * Complex.I)
    (by rw [Complex.exp_pi_mul_I]; exact isIntegral_one.neg)
    (by rw [Complex.exp_pi_mul_I, inv_neg, inv_one]; exact isIntegral_one.neg)
  simpa only [mul_div_cancel_right₀ _ Complex.I_ne_zero] using (logField R N).div_mem hp hi'

/-- No chosen prime divides `t`. This criterion works even for the first two cuts. -/
theorem natLog_mem_logField (R : Set J) (N t : ℕ) (ht : 0 < t)
    (h : ∀ m : PositiveIndex, N ≤ m.val → ¬factorPrime m ∣ t) :
    (Real.log t : ℂ) ∈ logField R N := by
  have he : Complex.exp (Real.log t : ℂ) = ((t : ℚ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]
    simp
  let z : algLogs := ⟨_, mem_algLogs.mpr (mem_algebraicClosure_iff.mp
    (exp_realLog_mem (by positivity : (0 : ℝ) < t) (by simp)))⟩
  apply logSpace_mem z
  intro i hi
  let : Fact (factorPrime (rowFactor i)).Prime := ⟨factorPrime_prime _⟩
  change logVal (factorPrime (rowFactor i)) z = 0
  rw [logVal_rat _ z he, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (h _ hi)]
  simp

theorem log_five_mem_logField (R : Set J) (N : ℕ) :
    (Real.log 5 : ℂ) ∈ logField R N := by
  simpa using natLog_mem_logField R N 5 (by decide) (fun m _ h =>
    factorPrime_ne_five m ((Nat.prime_dvd_prime_iff_eq (factorPrime_prime m)
      Nat.prime_five).mp h))

theorem smallLog_mem_logField (R : Set J) {N t : ℕ} (hN : 3 ≤ N) (ht : 0 < t)
    (hlt : t < 6 * N - 1) : (Real.log t : ℂ) ∈ logField R N := by
  apply natLog_mem_logField R N t ht
  intro m hm hd
  have := Nat.le_of_dvd ht hd
  have := factorPrime_lower (hN.trans hm)
  omega

theorem normSupport_mem_logField (R : Set J) {N : ℕ} (hN : 3 ≤ N) (z : algLogs)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], 6 * N - 1 ≤ p → logVal p z = 0) :
    (z : ℂ) ∈ logField R N := by
  apply logSpace_mem z
  intro i hi
  let : Fact (factorPrime (rowFactor i)).Prime := ⟨factorPrime_prime _⟩
  apply h (factorPrime (rowFactor i))
  exact le_trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 hi) 1)
    (factorPrime_lower (hN.trans hi))

end TailProof

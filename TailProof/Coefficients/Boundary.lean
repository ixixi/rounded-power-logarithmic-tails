module

public import TailProof.Coefficients.Final

/-! Sharpness of the strict inequality in the integer logarithm criterion. -/

public section

namespace TailProof

open OrbitProof Set

theorem log_sixteen_mem (R : Set J) : (Real.log 16 : ℂ) ∈ logField R 3 := by
  simpa using smallLog_mem_logField R (N := 3) (t := 16) (by decide) (by decide) (by decide)

theorem B_three : B 3 = 17 := by
  have hb := B_eq (m := 2) (by decide)
  rw [B_two] at hb
  have ht := trace_recurrence 1
  norm_num at hb ht
  have he : (B 3 : ℝ) = 17 := by
    rw [B_eq (by decide)]
    linarith [gamma_add_alpha]
  exact_mod_cast he

theorem mixedField_three : mixedField univ 3 =
    (IntermediateField.adjoin (mixedField univ 1)
      ({logFactor ⟨1, by decide⟩, logFactor ⟨2, by decide⟩} : Set ℂ)).restrictScalars k := by
  rw [mixedField_eq, ← rowFactor_eq_diff]
  have he : (logFactor ∘ rowFactor (R := univ)) '' {p | p.1.val.val * 5 ^ p.2 < 3} =
      ({logFactor ⟨1, by decide⟩, logFactor ⟨2, by decide⟩} : Set ℂ) := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      change (rowFactor p).val < 3 at hp
      have := (rowFactor p).property
      rcases (show (rowFactor p).val = 1 ∨ (rowFactor p).val = 2 by omega) with h | h
      · exact Or.inl (congrArg logFactor (Subtype.ext h))
      · exact Or.inr (congrArg logFactor (Subtype.ext h))
    · rintro (rfl | rfl)
      · exact ⟨(⟨⟨1, by decide⟩, mem_univ _⟩, 0), by change 1 * 5 ^ 0 < 3; decide, rfl⟩
      · exact ⟨(⟨⟨2, by decide⟩, mem_univ _⟩, 0), by change 2 * 5 ^ 0 < 3; decide, rfl⟩
  rw [he]

/-- In the full set of rows the new difference at index three rules out
the endpoint of the integer logarithm bound. -/
theorem log_seventeen_notMem : (Real.log 17 : ℂ) ∉ logField univ 3 := by
  let d : J := ⟨3, by decide⟩
  let p : ↥(univ : Set J) × ℕ := (⟨d, mem_univ _⟩, 0)
  have hi := late_differences univ 3 orbitField le_rfl
  rw [← rowFactor_eq_diff] at hi
  have ht : Transcendental (mixedField univ 3) (logFactor (rowFactor p)) :=
    hi.transcendental ⟨p, by change 3 ≤ 3 * 5 ^ 0; decide⟩
  intro h
  have hl : logFactor (rowFactor p) ∈ logField univ 3 := by
    have hγ := log_gamma_mem_logField univ 3
    change (Real.log ((B 3 : ℝ) / γ ^ 3) : ℂ) ∈ logField univ 3
    rw [B_three, Real.log_div (by norm_num) (pow_ne_zero _ gamma_pos.ne'), Real.log_pow]
    push_cast
    exact (logField univ 3).sub_mem h ((logField univ 3).mul_mem (by simp) hγ)
  have hmix : logFactor (rowFactor p) ∈ mixedField univ 3 :=
    (show logField univ 3 ≤ mixedField univ 3 from le_sup_right) hl
  exact ht (isAlgebraic_algebraMap (A := ℂ) (⟨_, hmix⟩ : mixedField univ 3))

end TailProof

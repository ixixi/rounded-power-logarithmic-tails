module

public import TailProof.Coefficients.Basic

/-! Direct sums for all logarithms and for each cut, and the resulting field equalities. -/

@[expose] public noncomputable section

namespace TailProof

open Set Submodule

/-- The finite support of each norm valuation vector bounds the labels on which
it can be nonzero. -/
theorem logSpace_exhaustive (R : Set J) (z : algLogs) :
    ∃ N : ℕ, z ∈ logSpace R N := by
  obtain ⟨b, hb⟩ := (logVal_finite z).bddAbove
  refine ⟨b + 3, ?_⟩
  intro i hi
  change b + 3 ≤ (rowFactor i).val at hi
  by_contra hn
  have hl : factorPrime (rowFactor i) ≤ b := hb ⟨⟨factorPrime_prime _⟩, hn⟩
  have := factorPrime_lower (m := rowFactor i) (by omega)
  omega

theorem iSup_logField (R : Set J) :
    (⨆ N, logField R N) = IntermediateField.adjoin k (algLogs : Set ℂ) := by
  apply le_antisymm
  · refine iSup_le fun N => IntermediateField.adjoin.mono k _ _ ?_
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain ⟨N, hn⟩ := logSpace_exhaustive R ⟨z, hz⟩
    exact (le_iSup (logField R) N) (logSpace_mem _ hn)

theorem iUnion_logField (R : Set J) :
    (⋃ N, (logField R N : Set ℂ)) =
      (IntermediateField.adjoin k (algLogs : Set ℂ) : Set ℂ) := by
  rw [← IntermediateField.coe_iSup_of_directed (logField_mono R).directed_le, iSup_logField]

/-- The finite-cut decomposition, also valid for the empty set of rows. -/
theorem logSpace_eq (R : Set J) (N : ℕ) :
    logSpace R N = logSpace R 1 ⊔ span ℚ ((factorLog ∘ rowFactor) ''
      {p : R × ℕ | p.1.val.val * 5 ^ p.2 < N}) :=
  Triangular.cut_eq (fun p : R × ℕ => (rowFactor p).val) (factorVal ∘ rowFactor)
    (factorLog ∘ rowFactor) (Subtype.val_injective.comp (rowFactor_injective R))
    (fun p => (rowFactor p).property) (fun _ _ h => factorVal_zero h)
    (fun _ => (factorVal_pos _).ne') N

/-- The kernel and the span of the labelled differences are complementary. -/
theorem logSpace_compl (R : Set J) : IsCompl (logSpace R 1)
    (span ℚ (range (factorLog ∘ rowFactor (R := R)))) := by
  constructor
  · exact Triangular.disjoint (fun p : R × ℕ => (rowFactor p).val) (factorVal ∘ rowFactor)
      (factorLog ∘ rowFactor) (Subtype.val_injective.comp (rowFactor_injective R))
      (fun p => (rowFactor p).property) (fun _ _ h => factorVal_zero h)
      (fun _ => (factorVal_pos _).ne')
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    obtain ⟨N, hn⟩ := logSpace_exhaustive R z
    rw [logSpace_eq] at hn
    exact (show logSpace R 1 ⊔ span ℚ ((factorLog ∘ rowFactor) ''
      {p : R × ℕ | p.1.val.val * 5 ^ p.2 < N}) ≤
      logSpace R 1 ⊔ span ℚ (range (factorLog ∘ rowFactor (R := R))) from
      sup_le_sup_left (span_mono (image_subset_range _ _)) _) hn

theorem logSpace_disjoint (R : Set J) (N : ℕ) :
    Disjoint (logSpace R 1) (span ℚ ((factorLog ∘ rowFactor) ''
      {p : R × ℕ | p.1.val.val * 5 ^ p.2 < N})) :=
  (logSpace_compl R).disjoint.mono_right (span_mono (image_subset_range _ _))

/-- A subfield containing the generators also contains their rational span. -/
theorem log_span_mem {F : IntermediateField k ℂ} {s : Set algLogs}
    (h : ∀ x ∈ s, (x : ℂ) ∈ F) {z : algLogs} (hz : z ∈ span ℚ s) :
    (z : ℂ) ∈ F := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact F.zero_mem
  | add x y _ _ hx hy => exact F.add_mem hx hy
  | smul q x _ hx =>
    change q • (x : ℂ) ∈ F
    rw [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
    exact F.mul_mem (SubfieldClass.ratCast_mem F q) hx

theorem logField_of_span {R : Set J} {N : ℕ} {I : Type} (f : I → algLogs)
    (hf : span ℚ (range f) = logSpace R N) :
    logField R N = IntermediateField.adjoin k (range (algLogs.subtype ∘ f)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← hf] at hx
    refine log_span_mem ?_ hx
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    apply logSpace_mem (f i)
    rw [← hf]
    exact subset_span (mem_range_self i)

/-- The logarithms of the normalized factors coincide with the labelled differences. -/
theorem rowFactor_eq_diff (R : Set J) :
    logFactor ∘ rowFactor (R := R) =
      (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2 + 1) : ℂ)) := by
  funext p
  simp only [Function.comp_apply, logFactor, rowFactor, rowIndex, ← Complex.ofReal_sub, Y_diff]

theorem logField_eq (R : Set J) (N : ℕ) :
    logField R N = logField R 1 ⊔ IntermediateField.adjoin k
      ((fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ)) ''
        {p | p.1.val.val * 5 ^ p.2 < N}) := by
  rw [← rowFactor_eq_diff]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [logSpace_eq] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    let T := IntermediateField.adjoin k ((logFactor ∘ rowFactor) ''
      {p : R × ℕ | p.1.val.val * 5 ^ p.2 < N})
    refine (logField R 1 ⊔ T).add_mem
      ((show logField R 1 ≤ logField R 1 ⊔ T from le_sup_left) (logSpace_mem y hy))
      ((show T ≤ logField R 1 ⊔ T from le_sup_right) (log_span_mem ?_ hz))
    rintro _ ⟨i, hi, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨i, hi, rfl⟩
  · refine sup_le (IntermediateField.adjoin.mono k _ _ (image_mono ?_))
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · exact fun _ hx i _ => hx i (rowFactor i).property
    · rintro _ ⟨i, hi, rfl⟩
      exact logFactor_mem_logField R (rowFactor i) hi

theorem sup_logField_eq (R : Set J) (N : ℕ) (C : IntermediateField k ℂ) :
    C ⊔ logField R N = (IntermediateField.adjoin ↥(C ⊔ logField R 1)
      ((fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ)) ''
        {p | p.1.val.val * 5 ^ p.2 < N})).restrictScalars k := by
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, logField_eq R N, sup_assoc]

theorem mixedField_eq (R : Set J) (N : ℕ) :
    mixedField R N = (IntermediateField.adjoin (mixedField R 1)
      ((fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ)) ''
        {p | p.1.val.val * 5 ^ p.2 < N})).restrictScalars k :=
  sup_logField_eq R N OrbitProof.orbitField

/-- At the union, adjoining all labelled differences has exactly the effect
of adjoining all logarithms of nonzero algebraic numbers. -/
theorem sup_logField_top_eq (R : Set J) (C : IntermediateField k ℂ) :
    C ⊔ IntermediateField.adjoin k (algLogs : Set ℂ) =
    (IntermediateField.adjoin ↥(C ⊔ logField R 1) (range
      (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ)))).restrictScalars k := by
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_assoc]
  apply congrArg (C ⊔ ·)
  apply le_antisymm
  · rw [← iSup_logField R]
    exact iSup_le fun N => by
      rw [logField_eq R N]
      exact sup_le_sup_left (IntermediateField.adjoin.mono k _ _ (image_subset_range _ _)) _
  · apply sup_le
    · rw [← iSup_logField R]
      exact le_iSup (logField R) 1
    · rw [← rowFactor_eq_diff]
      apply IntermediateField.adjoin.mono
      rintro _ ⟨p, rfl⟩
      exact (factorLog (rowFactor p)).property

end TailProof

module

public import TailProof.Coefficients.Decomposition
public import TailProof.Coefficients.Roots
public import TailProof.Arithmetic.DiffFinal

/-! Algebraic independence over the increasing fields of logarithms. -/

public section

namespace TailProof

open OAI.NumberTheory.Transcendence OrbitProof Set Submodule

theorem logField_productAI (R : Set J) (N : ℕ) :
    AlgebraicIndependent (logField R N) (fun d : J => (M d.val : ℂ)) :=
  independent_over_disjoint (periodSeparation.symm.of_le_right (logField_le_period R N))
    (fun d => product_mem_field d.property.1) productAI

/-- The logarithm theorem and separation apply to any rationally independent
family of logarithms, with no restriction on the branches. -/
theorem independent_algLogs {I : Type} {f : I → algLogs}
    (hf : LinearIndependent ℚ f) (C : IntermediateField k ℂ) (hC : C ≤ orbitField) :
    AlgebraicIndependent C (algLogs.subtype ∘ f) := by
  have he : ∀ i, Complex.exp ((algLogs.subtype ∘ f) i) ∈ k :=
    fun i => mem_algebraicClosure_iff.mpr (mem_algLogs.mp (f i).property)
  exact independent_over_disjoint (periodSeparation.of_le_right hC)
    (fun i => Curves.log_mem_periodField (he i))
    (MixedTate.algebraicIndependent_logarithms _ _ he
      (hf.map' _ (LinearMap.ker_eq_bot.mpr algLogs.subtype_injective)))

private theorem adjoin_independent {I : Type} {f : I → ℂ}
    (C : IntermediateField k ℂ) (s : Set ℂ)
    (h : AlgebraicIndependent (Algebra.adjoin C s) f) :
    AlgebraicIndependent ((IntermediateField.adjoin C s).restrictScalars k) f := by
  have ht : AlgebraicIndependent (IntermediateField.adjoin C s) f :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr h
  exact ht

/-- Adjoin the entire kernel by adjoining its basis. -/
theorem sup_differences (R : Set J) (C : IntermediateField k ℂ) (hC : C ≤ orbitField) :
    AlgebraicIndependent ↥(C ⊔ logField R 1)
      (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ)) := by
  let b := Module.Free.chooseBasis ℚ (logSpace R 1)
  let v := (logSpace R 1).subtype ∘ b
  have hv : LinearIndependent ℚ v :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (logSpace R 1).subtype_injective)
  have hs : span ℚ (range v) = logSpace R 1 := by
    rw [show v = (logSpace R 1).subtype ∘ b by rfl, range_comp, Submodule.span_image,
      b.span_eq, Submodule.map_subtype_top]
  let z := factorLog ∘ rowFactor (R := R)
  have hz : LinearIndependent ℚ z :=
    LinearIndependent.of_comp algLogs.subtype (independent_logs.comp _ (rowFactor_injective R))
  have hd : Disjoint (span ℚ (range z)) (span ℚ (range v)) := by
    rw [hs]
    exact (logSpace_compl R).disjoint.symm
  have ha := independent_algLogs (hz.sum_type hv hd) C hC
  have he : algLogs.subtype ∘ Sum.elim z v =
      Sum.elim (logFactor ∘ rowFactor (R := R)) (algLogs.subtype ∘ v) := by
    funext i
    cases i <;> rfl
  rw [he, rowFactor_eq_diff] at ha
  rw [logField_of_span v hs, ← IntermediateField.restrictScalars_adjoin_eq_sup]
  exact adjoin_independent C _ (AlgebraicIndependent.sumElim_iff.mp ha).2

theorem mixed_differences (R : Set J) :
    AlgebraicIndependent (mixedField R 1)
      (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ)) :=
  sup_differences R orbitField le_rfl

theorem late_differences (R : Set J) (N : ℕ)
    (C : IntermediateField k ℂ) (hC : C ≤ orbitField) :
    AlgebraicIndepOn ↥(C ⊔ logField R N)
      (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2+1) : ℂ))
      {p | N ≤ p.1.val.val * 5 ^ p.2} := by
  let s := {p : R × ℕ | p.1.val.val * 5 ^ p.2 < N}
  have he : {p : R × ℕ | N ≤ p.1.val.val * 5 ^ p.2} = sᶜ := by ext; simp [s]
  rw [he, sup_logField_eq]
  exact adjoin_independent (C ⊔ logField R 1) _
    ((AlgebraicIndependent.iff_adjoin_image s).mp (sup_differences R C hC)).2

end TailProof

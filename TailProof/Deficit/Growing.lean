module

public import TailProof.Deficit.Sharp
public import TailProof.Deficit.Stable
public import TailProof.Optimal.Growing

/-! Deficiencies and stable ranks with growing coefficients and all
representative products of the specified rows. -/

@[expose] public noncomputable section

open Set IntermediateField OrbitProof

namespace TailProof

/-- Adjoining exactly the representative products of the specified rows. -/
theorem logField_representatives (R : Finset J) (N : ℕ) :
    (adjoin (logField R N) (range (representatives R))).restrictScalars k =
      representativeField R ⊔ logField R N := by
  rw [restrictScalars_adjoin_eq_sup, sup_comm]
  rfl

theorem representativesIndependent (R : Finset J) (N : ℕ) :
    AlgebraicIndependent (logField R N) (representatives R) :=
  (logField_productAI R N).comp (Subtype.val : R → J) Subtype.val_injective

/-- The total loss is bounded using any intermediate field containing
these representatives and any admissible sequence of thresholds. -/
theorem growingDeficitOver (R : Finset J) (K : IntermediateField k ℂ)
    (hk : representativeField R ≤ K) (hK : K ≤ orbitField)
    (b : ℕ → ℕ) (hb : ∀ t, 1 ≤ b t)
    (hu : ∀ t, ∀ d : R, b t ≤ d.val.val * 5 ^ (t - 1)) (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit (logField R (b t)) R t ≤
      R.card - headRank ↥(K ⊔ logField R 1) (fun i : R => fun r => (Y i.val r : ℂ)) := by
  obtain ⟨exc, h, he⟩ := @orderedLogsOptimal R (inferInstance : Fintype R) K hK
  have hi (t : ℕ) : AlgebraicIndependent (logField R (b t)) (timeSlice R exc t) := by
    apply timeSlice_of_adjoin (representativesIndependent R (b t))
    let f : {d : R // exc d ≠ some t} → OrderedKept R exc (b t) :=
      fun d => ⟨(d.val, t), d.property, hu t d.val⟩
    have hf : Function.Injective f := fun _ _ e =>
      Subtype.ext (congrArg (fun p : OrderedKept R exc (b t) => p.val.1) e)
    have hsub : (adjoin (logField R (b t)) (range (representatives R))).restrictScalars k ≤
        K ⊔ logField R (b t) := by
      rw [logField_representatives]
      exact sup_le_sup hk le_rfl
    exact independentOverSubfield hsub ((h (b t) (hb t)).comp f hf)
  have hs := totalDeficit_of_slices (fun t => logField R (b t)) hi T
  have he' : (Finset.univ.filter (fun i : R => exc i ≠ none)).card =
      Fintype.card R - headRank ↥(K ⊔ logField R 1) (fun i : R => fun r => (Y i.val r : ℂ)) := he
  rwa [he', Fintype.card_coe] at hs

/-- The common cut at each time, with the rank taken over all
logarithms in the limiting field. -/
theorem growingDeficitAt (R : Finset J) (h : R.Nonempty)
    (K : IntermediateField k ℂ) (hk : representativeField R ≤ K) (hK : K ≤ orbitField)
    (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit (logField R ((R.min' h).val * 5 ^ (t - 1))) R t ≤
      R.card - (finalHeadRank R K univ).toNat := by
  have he : headRank ↥(K ⊔ logField R 1) (fun i : R => fun r => (Y i.val r : ℂ)) =
      (finalHeadRank R K univ).toNat := by
    let H := K ⊔ adjoin k (algLogs : Set ℂ)
    refine (headRank_eq_allLogs R K).trans ?_
    exact congrArg (fun S : Set ℂ => (Algebra.trdeg H (adjoin H S)).toNat)
      (Set.image_univ (f := fun i : R => (Y i.val 0 : ℂ))).symm
  rw [← he]
  apply growingDeficitOver R K hk hK
  · intro t
    exact Nat.mul_pos (R.min' h).property.1 (by positivity)
  · exact fun _ d => Nat.mul_le_mul_right _ (R.min'_le d.val d.property)

/-- The bound from the smallest field containing the specified products. -/
theorem growingDeficit (R : Finset J) (h : R.Nonempty) (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit (logField R ((R.min' h).val * 5 ^ (t - 1))) R t ≤
      R.card - headRank ↥(representativeField R ⊔ logField R 1)
        (fun i : R => fun r => (Y i.val r : ℂ)) := by
  apply growingDeficitOver R (representativeField R) le_rfl
    ((representativeField_le R).trans K0_le_orbitField)
  · intro t
    exact Nat.mul_pos (R.min' h).property.1 (by positivity)
  · exact fun _ d => Nat.mul_le_mul_right _ (R.min'_le d.val d.property)

/-- The same rank formula gains one degree per row on adjoining the
representative products over the logarithmic coefficient field. -/
theorem stableRankWithProducts (R : Finset J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset (R × ℕ),
      Algebra.trdeg (logField R N)
        (adjoin (logField R N) (range (representatives R) ∪ rowLogs R '' (S : Set (R × ℕ)))) =
      (R.card : Cardinal) + ((lateAt N S).card +
        finalHeadRank R (representativeField R) (earlyRows N S)) := by
  obtain ⟨N₀, h⟩ := stableRank R (representativeField R)
    ((representativeField_le R).trans K0_le_orbitField)
  refine ⟨N₀, fun N hn S => ?_⟩
  rw [trdegAdjoin_union, trdegOfIndependent (representativesIndependent R N),
    Cardinal.mk_fintype, Fintype.card_coe]
  have ht := h N hn S
  rw [← logField_representatives] at ht
  exact congrArg ((↑R.card : Cardinal) + ·) ht

end TailProof

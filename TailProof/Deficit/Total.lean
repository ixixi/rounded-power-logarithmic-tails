module

public import TailProof.Deficit.Rank
public import TailProof.Arithmetic.DiffFinal

/-! The total deficiency over any finite set of times, counted with multiplicity. -/

@[expose] public noncomputable section
open Set

namespace TailProof

/-- The loss of transcendence degree at a specified time. -/
def timeDeficit (F : Type) [Field F] [Algebra F ℂ] (R : Finset J) (t : ℕ) : ℕ :=
  2 * R.card - Cardinal.toNat (Algebra.trdeg F (IntermediateField.adjoin F (range (atTime R t))))

/-- The row labels retained at a given time. Products are kept in all rows. -/
def timeSlice (R : Finset J) (exc : R → Option ℕ) (t : ℕ) :
    R ⊕ {d : R // exc d ≠ some t} → ℂ :=
  Sum.elim (fun d : R => (M d.val.val : ℂ)) (fun d => (Y d.val.val t : ℂ))

/-- At each time the loss is at most the number of omitted logarithms there. -/
theorem timeDeficit_le {F : Type} [Field F] [Algebra F ℂ] [Algebra k F]
    [IsScalarTower k F ℂ] {R : Finset J} {exc : R → Option ℕ} {t : ℕ}
    (h : AlgebraicIndependent F (timeSlice R exc t)) :
    timeDeficit F R t ≤ (Finset.univ.filter (fun d : R => exc d = some t)).card := by
  choose c hc he using fun d : R => X_eq_mul d.val t
  let m : R ⊕ {d : R // exc d ≠ some t} → F :=
    Sum.elim (fun d => algebraMap k F (c d)) (fun _ => 1)
  have hm : ∀ i, m i ≠ 0 := by
    rintro (i | i)
    · exact (map_ne_zero_iff _ (algebraMap k F).injective).mpr (hc i)
    · exact one_ne_zero
  have hs : range (fun i => timeSlice R exc t i * algebraMap F ℂ (m i)) ⊆
      range (atTime R t) := by
    rintro _ ⟨d | d, rfl⟩
    · refine ⟨.inl d, ?_⟩
      change (X d.val t : ℂ) = M d.val.val * algebraMap F ℂ (algebraMap k F (c d))
      rw [← IsScalarTower.algebraMap_apply k F ℂ]
      exact he d
    · exact ⟨.inr d.val, by simp [atTime, timeSlice, m]⟩
  have hl := card_le_trdegAdjoin F (atTime R t) (scaleIndependent h m hm) hs
  rw [Fintype.card_sum, Fintype.card_subtype (fun d : R => exc d ≠ some t), Fintype.card_coe] at hl
  have hh := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun d : R => exc d = some t)
  rw [Finset.card_univ, Fintype.card_coe] at hh
  simp only [ne_eq] at hl
  unfold timeDeficit
  apply Nat.sub_le_iff_le_add.mpr
  omega

/-- One omission per row bounds the sum of the multiplicities even for a
coefficient field that changes with the time. -/
theorem totalDeficit_of_slices (F : ℕ → Type) [∀ t, Field (F t)]
    [∀ t, Algebra (F t) ℂ] [∀ t, Algebra k (F t)] [∀ t, IsScalarTower k (F t) ℂ]
    {R : Finset J} {exc : R → Option ℕ}
    (h : ∀ t, AlgebraicIndependent (F t) (timeSlice R exc t)) (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit (F t) R t ≤
      (Finset.univ.filter (fun d : R => exc d ≠ none)).card := by
  calc
    _ ≤ ∑ t ∈ T, ∑ d : R, if exc d = some t then 1 else 0 := by
      apply Finset.sum_le_sum
      intro t _
      simpa only [Finset.sum_boole, Nat.cast_id] using timeDeficit_le (h t)
    _ ≤ ∑ d : R, if exc d ≠ none then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro d _
      cases e : exc d with
      | none => simp
      | some t => simp only [Option.some.injEq, ne_eq, reduceCtorEq, not_false_eq_true,
          ite_true, Finset.sum_ite_eq]; split <;> simp
    _ = _ := by rw [Finset.sum_boole, Nat.cast_id]

/-- The infinite sum of nonnegative integer losses is bounded by the number
of rows, expressed uniformly over all finite sets of natural times. -/
theorem totalDeficit (R : Finset J) (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit k R t ≤ R.card := by
  obtain ⟨exc, _, _, h⟩ := joint
  let e : R → Option ℕ := fun d => exc d.val
  have hi : ∀ t, AlgebraicIndependent k (timeSlice R e t) := by
    intro t
    let f : {d : R // e d ≠ some t} → Kept exc :=
      fun d => ⟨(d.val.val, t), d.property⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext
      (Subtype.ext (congrArg (fun p : Kept exc => p.val.1) he))
    have hg := h.comp (Sum.map (Subtype.val : R → J) f)
      (Sum.map_injective.mpr ⟨Subtype.val_injective, hf⟩)
    have he : timeSlice R e t = jointFamily exc ∘ Sum.map (Subtype.val : R → J) f := by
      funext i
      cases i <;> rfl
    rwa [he]
  exact (totalDeficit_of_slices (fun _ => k) hi T).trans
    ((Finset.card_filter_le _ _).trans (by simp))

end TailProof

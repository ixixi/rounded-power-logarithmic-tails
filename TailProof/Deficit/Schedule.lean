module

public import TailProof.Deficit.Disjoint
public import TailProof.Deficit.Sharp

/-! Independent time changes in the rows and frequency bounds. -/

@[expose] public noncomputable section

open Set IntermediateField

namespace TailProof

/-- A tuple sampled at possibly different times in different rows. -/
def sampled (R : Finset J) (u : R → ℕ) : R ⊕ R → ℂ :=
  Sum.elim (fun d : R => (X d.val (u d) : ℂ)) (fun d : R => (Y d.val (u d) : ℂ))

theorem sampledField (R : Finset J) (u : R → ℕ) :
    adjoin k (range (sampled R u)) =
      adjoin k (range (representatives R) ∪ range (fun i : R => (Y i.val (u i) : ℂ))) := by
  let A := adjoin k (range (sampled R u))
  let B := adjoin k (range (representatives R) ∪ range (fun i : R => (Y i.val (u i) : ℂ)))
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · rintro _ ⟨i | i, rfl⟩
    · obtain ⟨c, -, hc⟩ := X_eq_mul i.val (u i)
      change (X i.val (u i) : ℂ) ∈ B
      rw [hc]
      exact B.mul_mem (subset_adjoin k _ (.inl (mem_range_self i))) (B.algebraMap_mem c)
    · exact subset_adjoin k _ (.inr (mem_range_self i))
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨c, hc, he⟩ := X_eq_mul i.val (u i)
      have hv : (X i.val (u i) : ℂ) ∈ A := subset_adjoin k _ ⟨.inl i, rfl⟩
      have hn : (c : ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [he] at hv
      change (M i.val.val : ℂ) ∈ A
      simpa only [mul_div_cancel_right₀ _ hn] using
        A.div_mem hv (show (c : ℂ) ∈ A from A.algebraMap_mem c)
    · exact subset_adjoin k _ ⟨.inr i, rfl⟩

/-- One degree per row comes from its representative product. -/
theorem sampledDeficit (R : Finset J) (u : R → ℕ) :
    2 * R.card - Cardinal.toNat (Algebra.trdeg k (adjoin k (range (sampled R u)))) =
    R.card - Cardinal.toNat (Algebra.trdeg (representativeField R)
      (adjoin (representativeField R) (range (fun i : R => (Y i.val (u i) : ℂ))))) := by
  have hm : AlgebraicIndependent k (representatives R) :=
    productAI.comp (Subtype.val : R → J) Subtype.val_injective
  have hf := (trdegAdjoin_le (representativeField R)
      (fun i : R => (Y i.val (u i) : ℂ))).trans_lt (Cardinal.lt_aleph0_of_finite _)
  unfold representativeField at hf ⊢
  rw [sampledField, trdegAdjoin_union, trdegOfIndependent hm, Cardinal.mk_fintype,
    Fintype.card_coe, Cardinal.toNat_add Cardinal.natCast_lt_aleph0 hf, Cardinal.toNat_natCast]
  omega

/-- The schedule may be different in every row, provided it never repeats
a time within one row. -/
theorem resampledDeficit (R : Finset J) (u : R → ℕ → ℕ)
    (hu : ∀ i, Function.Injective (u i)) (T : Finset ℕ) :
    ∑ t ∈ T, (2 * R.card - Cardinal.toNat
      (Algebra.trdeg k (adjoin k (range (sampled R (fun d => u d t)))))) ≤
    R.card - headRank (representativeField R) (fun i : R => fun r => (Y i.val r : ℂ)) := by
  let y := fun i : R => fun r => (Y i.val r : ℂ)
  let f := fun t (i : R) => (i, u i t)
  have hi (t : ℕ) : Function.Injective (f t) := fun _ _ h => (Prod.mk.inj h).1
  have hd : Pairwise (fun t t' => Disjoint (range (f t)) (range (f t'))) := by
    intro t t' hn
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    exact hn (hu _ he.symm)
  have hz : AlgebraicIndependent (representativeField R)
      (fun p : R × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) :=
    independentOverSubfield (representativeField_le R)
      (differences.comp (fun p : R × ℕ => (p.1.val, p.2))
        (fun _ _ e => Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2))
  have h := disjointDeficit y hz (fun t => range (f t)) (fun _ => finite_range _) hd T
  simp only [ncard_range_of_injective (hi _), Nat.card_eq_fintype_card, Fintype.card_coe] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro t _
  rw [sampledDeficit, ← range_comp]
  exact le_rfl

/-- Count times with a specified positive multiplicity of the loss. -/
theorem deficitFrequency (R : Finset J) (T : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    (T.filter (fun t => j ≤ timeDeficit k R t)).card ≤
      (R.card - headRank (representativeField R) (fun i : R => fun r => (Y i.val r : ℂ))) / j := by
  let A := T.filter (fun t => j ≤ timeDeficit k R t)
  apply (Nat.le_div_iff_mul_le hj).mpr
  calc
    A.card * j = ∑ _ ∈ A, j := by simp
    _ ≤ ∑ t ∈ A, timeDeficit k R t := Finset.sum_le_sum fun _ ht => (Finset.mem_filter.mp ht).2
    _ ≤ _ := sharpDeficit R A

end TailProof

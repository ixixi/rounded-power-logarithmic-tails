module

public import TailProof.Optimal.Exact
public import TailProof.Optimal.Finite

/-! The additive bound for disjoint finite sets of labels. -/

public section

open Set Function

namespace TailProof

/-- Supermodularity gives an additive bound when no label occurs twice. -/
theorem disjointNullities {X D : Type} (M : Matroid X) (T : D → Set X)
    (hf : ∀ i, (T i).Finite) (hd : Pairwise (Disjoint on T)) (s : Finset D) :
    ∑ i ∈ s, labelNullity M (T i) ≤ labelNullity M (⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hdis : Disjoint (T i) (⋃ j ∈ s, T j) := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
      exact hd (fun e => hi (e ▸ hj))
    have hu : (⋃ j ∈ s, T j).Finite := s.finite_toSet.biUnion fun j _ => hf j
    have h := labelNullity_supermodular M (hf i) hu
    rw [disjoint_iff_inter_eq_empty.mp hdis, (labelNullity_zero M finite_empty).mpr M.empty_indep,
      zero_add] at h
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (Nat.add_le_add_left ih _).trans h

/-- For arbitrary row data, every finite subsum of the deficiencies of
disjoint windows is bounded by the optimal number of omissions. -/
theorem disjointDeficit {I K L D : Type} [Fintype I] [Field K] [Field L] [Algebra K L]
    (y : I → ℕ → L)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)))
    (T : D → Set (I × ℕ)) (hf : ∀ i, (T i).Finite) (hd : Pairwise (Disjoint on T))
    (s : Finset D) :
    ∑ i ∈ s, ((T i).ncard - Cardinal.toNat (Algebra.trdeg K
      (IntermediateField.adjoin K (Function.uncurry y '' T i)))) ≤
        Fintype.card I - headRank K y := by
  let M := labelled K (Function.uncurry y)
  have h₁ := disjointNullities M T hf hd s
  have hu : (⋃ i ∈ s, T i).Finite := s.finite_toSet.biUnion fun i _ => hf i
  have h₂ : labelNullity M (⋃ i ∈ s, T i) ≤ Fintype.card I - headRank K y := by
    rw [← ENat.natCast_le_natCast, castLabelNullity M hu]
    exact (maximumNullity y h).1 _ hu
  simpa only [labelNullity, M, ← Matroid.toENat_cRk_eq, labelledRank, Cardinal.toNat_toENat] using
    h₁.trans h₂

end TailProof

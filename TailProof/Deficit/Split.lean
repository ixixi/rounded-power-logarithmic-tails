module

public import TailProof.Deficit.Stabilization

/-! The contribution of translated heads and independent late vertices. -/

public section

open Set IntermediateField

namespace TailProof

variable {I F L : Type} [Field F] [Field L] [Algebra F L]

/-- Early values differ from their heads by field elements. Later values
are independent over the field of all heads. -/
theorem splitRank (x : I → L) (y : I × ℕ → L)
    (S T : Finset (I × ℕ)) (hT : T ⊆ S)
    (he : ∀ p ∈ S, p ∉ T → y p - x p.1 ∈ range (algebraMap F L))
    (hl : AlgebraicIndepOn (adjoin F (range x)) y (T : Set (I × ℕ))) :
    Algebra.trdeg F (adjoin F (y '' (S : Set (I × ℕ)))) =
      (T.card : Cardinal) + Algebra.trdeg F
        (adjoin F (x '' (Prod.fst '' ((S : Set (I × ℕ)) \ (T : Set (I × ℕ)))))) := by
  let U := (S : Set (I × ℕ)) \ (T : Set (I × ℕ))
  let X := x '' (Prod.fst '' U)
  let Z := y '' (T : Set (I × ℕ))
  have hgen : adjoin F (y '' (S : Set (I × ℕ))) = adjoin F (X ∪ Z) := by
    apply le_antisymm <;> apply adjoin_le_iff.mpr
    · rintro _ ⟨p, hp, rfl⟩
      by_cases ht : p ∈ T
      · exact subset_adjoin F _ (.inr ⟨p, ht, rfl⟩)
      obtain ⟨a, ha⟩ := he p hp ht
      have h1 : x p.1 ∈ adjoin F (X ∪ Z) :=
        subset_adjoin F _ (.inl ⟨_, ⟨p, ⟨hp, ht⟩, rfl⟩, rfl⟩)
      have h2 := (adjoin F (X ∪ Z)).algebraMap_mem a
      rw [ha] at h2
      simpa using add_mem h2 h1
    · rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨a, ha⟩ := he p hp.1 hp.2
        let W := adjoin F (y '' (S : Set (I × ℕ)))
        have h1 : y p ∈ W := subset_adjoin F _ ⟨p, hp.1, rfl⟩
        have h2 := W.algebraMap_mem a
        rw [ha] at h2
        simpa using W.sub_mem h1 h2
      · exact subset_adjoin F _ ⟨p, hT hp, rfl⟩
  have hi : AlgebraicIndepOn (adjoin F X) y (T : Set (I × ℕ)) :=
    independentOverSubfield (adjoin.mono F X (range x) (image_subset_range x _)) hl
  rw [hgen, trdegAdjoin_union, add_comm]
  have ht : Algebra.trdeg (adjoin F X) (adjoin (adjoin F X) Z) = (T.card : Cardinal) := by
    unfold Z
    rw [Set.image_eq_range, trdegOfIndependent hi, Cardinal.mk_fintype]
    simp
  rw [ht]

end TailProof

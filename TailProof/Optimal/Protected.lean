module

public import TailProof.Optimal.Exact
public import TailProof.Optimal.Compact

/-! # Row restrictions and the protected-row criterion -/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I K L : Type} [Field K] [Field L] [Algebra K L] (y : I → ℕ → L)

private def embedRows (A : Set I) : A × ℕ → I × ℕ := fun p => (p.1.val, p.2)

private theorem embedRows_injective (A : Set I) : Function.Injective (embedRows A) := by
  intro p q hpq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (congrArg (fun p : I × ℕ => p.2) hpq)

private theorem restrictNullity (K : Type) [Field K] [Algebra K L] (A : Set I)
    (U : Set (A × ℕ)) :
    labelNullity (labelled K (Function.uncurry y)) (embedRows A '' U) =
      labelNullity (labelled K (Function.uncurry (fun i : A => y i.val))) U := by
  rw [labelNullity, labelNullity, (embedRows_injective A).injOn.ncard_image,
    labelled, labelled, Matroid.eRk_comap, Matroid.eRk_comap, image_image]
  rfl

/-- For any finite set of rows, the upper bound for nullity and a finite
witness attaining it use the difference field of those rows alone. -/
theorem rowNullity (h : AlgebraicIndependent K
    (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) (A : Set I) (ha : A.Finite) :
    let M := labelled K (Function.uncurry y)
    let d := A.ncard - headRank K (fun i : A => y i.val)
    (∀ T : Set (I × ℕ), T.Finite → Prod.fst '' T ⊆ A → labelNullity M T ≤ d) ∧
      ∃ T : Set (I × ℕ), T.Finite ∧ Prod.fst '' T ⊆ A ∧ labelNullity M T = d := by
  classical
  let := ha.fintype
  intro M d
  have hc : Fintype.card A = A.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨hupper, n, hn⟩ := maximumNullity (K := K) (fun i : A => y i.val)
    (h.comp (embedRows A) (embedRows_injective A))
  constructor
  · intro T ht hs
    let U := embedRows A ⁻¹' T
    have hu : U.Finite := ht.preimage (embedRows_injective A).injOn
    have he : embedRows A '' U = T := by
      apply image_preimage_eq_of_subset
      rintro ⟨i, r⟩ hp
      exact ⟨(⟨i, hs (mem_image_of_mem _ hp)⟩, r), rfl⟩
    rw [← he, restrictNullity, ← ENat.natCast_le_natCast, castLabelNullity _ hu]
    simpa only [hc] using hupper U hu
  · let U := (univ : Set A) ×ˢ Iio (n + 1)
    have hu : U.Finite := finite_univ.prod (finite_Iio _)
    refine ⟨embedRows A '' U, hu.image _, ?_, ?_⟩
    · rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact p.1.property
    · rw [restrictNullity, ← ENat.natCast_inj, castLabelNullity _ hu]
      simpa only [hc] using hn

theorem headRank_subset_le (K : Type) [Field K] [Algebra K L] (A : Set I) (ha : A.Finite) :
    headRank K (fun i : A => y i.val) ≤ A.ncard := by
  let := ha.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact headRank_le _ _

/-- Although each restriction has its own coefficient field, the resulting
rank of the initial values is submodular. -/
theorem headRank_submodular [Finite I] (h : AlgebraicIndependent K
    (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) (A B : Set I) :
    headRank K (fun i : ↥(A ∩ B) => y i.val) + headRank K (fun i : ↥(A ∪ B) => y i.val) ≤
      headRank K (fun i : A => y i.val) + headRank K (fun i : B => y i.val) := by
  obtain ⟨S, hs, hsa, he⟩ := (rowNullity y h A (toFinite _)).2
  obtain ⟨T, ht, htb, he'⟩ := (rowNullity y h B (toFinite _)).2
  have hu := (rowNullity y h (A ∪ B) (toFinite _)).1 (S ∪ T) (hs.union ht) (by
    rw [image_union]
    exact union_subset_union hsa htb)
  have hi := (rowNullity y h (A ∩ B) (toFinite _)).1 (S ∩ T) (hs.subset inter_subset_left)
    (image_inter_subset _ _ _ |>.trans (inter_subset_inter hsa htb))
  have hs' := labelNullity_supermodular (labelled K (Function.uncurry y)) hs ht
  have hc := ncard_union_add_ncard_inter A B
  have ha := headRank_subset_le y K (A ∪ B) (toFinite _)
  have hb := headRank_subset_le y K (A ∩ B) (toFinite _)
  omega

/-- A protected-row choice exists exactly when the inequalities hold on
every finite row set. The set of all rows itself may be infinite. -/
theorem protectionCriterion (K : Type) [Field K] [Algebra K L] (P : Set I)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) :
    (∃ exc : I → Option ℕ, (∀ i ∈ P, exc i = none) ∧ AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2)) ↔
    ∀ A : Set I, A.Finite → (P ∩ A).ncard ≤ headRank K (fun i : A => y i.val) := by
  classical
  let M := labelled K (Function.uncurry y)
  constructor
  · rintro ⟨exc, hp, hex⟩ A ha
    obtain ⟨T, ht, hsub, he⟩ := (rowNullity y h A ha).2
    let D := {p : I × ℕ | exc p.1 = some p.2}
    have hinj : InjOn Prod.fst D := by
      intro p hp q hq he
      change exc p.1 = some p.2 at hp
      rw [he, show exc q.1 = some q.2 from hq] at hp
      exact Prod.ext he (Option.some.inj hp.symm)
    have hs : Prod.fst '' (T ∩ D) ⊆ A \ P := by
      rintro _ ⟨p, ⟨htp, hdp⟩, rfl⟩
      refine ⟨hsub (mem_image_of_mem _ htp), fun hP => ?_⟩
      exact Option.some_ne_none _ ((hp _ hP).symm.trans hdp).symm
    have hl : labelNullity M T ≤ (A \ P).ncard := by
      have hi : M.Indep Dᶜ := labelledIndependent.mpr hex
      have hi' : M.Indep (T \ D) := hi.subset fun _ hx => hx.2
      rw [← ENat.natCast_le_natCast, castLabelNullity M ht, ha.sdiff.cast_ncard_eq]
      refine tsub_le_iff_right.mpr ?_
      rw [← encard_sdiff_add_encard_inter T D, add_comm]
      apply add_le_add
      · rw [← (hinj.mono inter_subset_right).encard_image]
        exact encard_mono hs
      · exact hi'.encard_le_eRk_of_subset sdiff_subset
    have hc := ncard_inter_add_ncard_sdiff_eq_ncard A P ha
    rw [inter_comm] at hc
    change labelNullity M T = _ at he
    omega
  · intro hh
    have hu : ∀ T : Set (I × ℕ), T.Finite → labelNullity M T ≤ (Prod.fst '' T \ P).ncard := by
      intro T ht
      have ha := ht.image Prod.fst
      have hb := (rowNullity y h _ ha).1 T ht Subset.rfl
      have hc := ncard_inter_add_ncard_sdiff_eq_ncard _ P ha
      rw [inter_comm] at hc
      have hd := hh _ ha
      change labelNullity M T ≤ _ at hb
      omega
    obtain ⟨D, hi, hp, hind⟩ := simultaneousProtection M Prod.fst P hu
    obtain ⟨exc, he, heq⟩ := encodeOmissions P hi hp
    have hD : D = {p : I × ℕ | exc p.1 = some p.2} := Set.ext fun p => (heq p).symm
    rw [hD] at hind
    have hi' := (labelledIndependent (K := K) (z := Function.uncurry y)
      (A := {p : I × ℕ | exc p.1 = some p.2}ᶜ)).mp hind
    exact ⟨exc, he, hi'⟩

end TailProof

module

public import TailProof.Optimal.Rank

/-!
# A finite witness for the number of required omissions

All initial values lie in the algebraic closure of a basis of them together
with the differences. Finitarity gives a single finite rectangular witness.
-/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I L : Type} [Field L] {K : Type} [Field K] [Algebra K L]

omit [Field L] in
private theorem finite_prefix {u : I × ℕ → L} {H T : Set L} (hf : T.Finite)
    (hs : T ⊆ range u ∪ H) :
    ∃ n : ℕ, T ⊆ u '' (univ ×ˢ Iio n) ∪ H := by
  induction T, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨n, hn⟩ := ih ((subset_insert _ _).trans hs)
    rcases hs (mem_insert _ _) with ⟨p, rfl⟩ | hx
    · refine ⟨max n (p.2 + 1), insert_subset (Or.inl ⟨p, ⟨trivial, ?_⟩, rfl⟩)
        (hn.trans (union_subset_union_left _ (image_mono ?_)))⟩
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
      · exact Set.prod_mono_right (Set.Iio_subset_Iio (le_max_left ..))
    · exact ⟨n, insert_subset (.inr hx) hn⟩

/-- Some finite initial rectangle already has nullity at least the number
of rows minus the rank of the initial values. No independence hypothesis
on the differences is needed for this direction. -/
theorem rectangleBound [Fintype I] (K : Type) [Field K] [Algebra K L] (y : I → ℕ → L) :
    ∃ n : ℕ, let T := (univ : Set I) ×ˢ Iio (n + 1)
             ((Fintype.card I - headRank K y : ℕ) : ℕ∞) ≤
               T.encard - (labelled K (Function.uncurry y)).eRk T := by
  let z : I × ℕ → L := fun p => y p.1 p.2 - y p.1 (p.2 + 1)
  let a := fun i => y i 0
  let M := AlgebraicIndependent.matroid K L
  obtain ⟨B, hb⟩ := (labelled (differenceField K y) a).exists_isBasis univ
    (by simp [labelled])
  have hcl : range a ⊆ M.closure (range z ∪ a '' B) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, ← IntermediateField.isAlgebraic_adjoin_iff,
      ← IntermediateField.adjoin_adjoin_left]
    exact (labelledClosure (K := differenceField K y) (z := a) (A := B) (i := i)).mp
      (hb.subset_closure (mem_univ i))
  obtain ⟨U, hU, hf, _, ha⟩ :=
    Matroid.exists_subset_finite_closure_of_subset_closure (finite_range a) hcl
  obtain ⟨n, hn⟩ := finite_prefix hf hU
  let S := (univ : Set I) ×ˢ Iio n
  let T := (univ : Set I) ×ˢ Iio (n + 1)
  let V := z '' S ∪ a '' B
  let D := IntermediateField.adjoin K V
  have hi : ∀ i r, r ≤ n → IsAlgebraic D (y i r) := by
    intro i r hr
    induction r with
    | zero =>
      have hx := M.closure_subset_closure hn (ha (mem_range_self i))
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
        Subalgebra.mem_algebraicClosure, ← IntermediateField.isAlgebraic_adjoin_iff] at hx
      exact hx
    | succ r ih =>
      have hz : z (i, r) ∈ D :=
        IntermediateField.subset_adjoin K V (.inl ⟨(i, r), ⟨trivial, hr⟩, rfl⟩)
      have hd : IsAlgebraic D (y i r - y i (r + 1)) :=
        isAlgebraic_algebraMap (⟨z (i, r), hz⟩ : D)
      simpa only [sub_sub_cancel] using (ih (Nat.le_of_succ_le hr)).sub hd
  have ht : Function.uncurry y '' T ⊆ M.closure V := by
    rintro _ ⟨⟨i, r⟩, hp, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, ← IntermediateField.isAlgebraic_adjoin_iff]
    exact hi i r (Nat.le_of_lt_succ hp.2)
  have hc (m : ℕ) : ((univ : Set I) ×ˢ Iio m).encard =
      ((Fintype.card I * m : ℕ) : ℕ∞) := by
    rw [encard_prod, ← (Set.finite_Iio _).cast_ncard_eq]
    simp
  have hr : (labelled K (Function.uncurry y)).eRk T ≤
      ((Fintype.card I * n + B.ncard : ℕ) : ℕ∞) := calc
    _ = M.eRk (Function.uncurry y '' T) := Matroid.eRk_comap _ _
    _ ≤ M.eRk (M.closure V) := M.eRk_mono ht
    _ = M.eRk V := M.eRk_closure_eq _
    _ ≤ V.encard := M.eRk_le_encard _
    _ ≤ (z '' S).encard + (a '' B).encard := encard_union_le _ _
    _ ≤ S.encard + B.encard := add_le_add (encard_image_le _ _) (encard_image_le _ _)
    _ = _ := by rw [hc n, ← (toFinite B).cast_ncard_eq, Nat.cast_add]
  refine ⟨n, ?_⟩
  change _ ≤ T.encard - (labelled K (Function.uncurry y)).eRk T
  refine le_trans ?_ (tsub_le_tsub_left hr T.encard)
  rw [hc (n + 1), headRank_eq K y hb, ← ENat.natCast_sub]
  exact_mod_cast (show Fintype.card I - B.ncard ≤
    Fintype.card I * (n + 1) - (Fintype.card I * n + B.ncard) by rw [Nat.mul_succ]; omega)

theorem omissionsCount [Fintype I] (exc : I → Option ℕ) :
    {p : I × ℕ | exc p.1 = some p.2}.encard =
      (Finset.univ.filter (fun i => exc i ≠ none)).card := by
  let D := {p : I × ℕ | exc p.1 = some p.2}
  have hi : InjOn Prod.fst D := by
    intro p hp q hq hpq
    change exc p.1 = some p.2 at hp
    rw [hpq, show exc q.1 = some q.2 from hq] at hp
    exact Prod.ext hpq (Option.some.inj hp.symm)
  have he : Prod.fst '' D = ↑(Finset.univ.filter (fun i => exc i ≠ none)) := by
    ext i
    simp only [D, mem_image, Prod.exists, mem_ofPred, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases h : exc i <;> simp [h]
  rw [← hi.encard_image, he, Set.encard_coe_eq_coe_finsetCard]

/-- Every admissible choice must omit at least this many labels. -/
theorem omissionsLowerBound [Fintype I] (y : I → ℕ → L) {exc : I → Option ℕ}
    (h : AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2)) :
    Fintype.card I - headRank K y ≤ (Finset.univ.filter (fun i => exc i ≠ none)).card := by
  obtain ⟨n, hn⟩ := rectangleBound K y
  let T := (univ : Set I) ×ˢ Iio (n + 1)
  have hd : (labelled K (Function.uncurry y)).Indep {p : I × ℕ | exc p.1 = some p.2}ᶜ :=
    labelledIndependent.mpr h
  have ht := (boundDeficiency hd T).trans_eq (omissionsCount exc)
  exact_mod_cast hn.trans ht

end TailProof

module

public import TailProof.Optimal.Bound
public import TailProof.Ordered.Rays

/-! # The exact number of omissions and the maximum finite nullity -/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I K L : Type} [Field K] [Field L] [Algebra K L] [Fintype I]

/-- Every admissible choice protecting as many rows as the initial rank
already attains the minimum. -/
theorem countOfProtected (y : I → ℕ → L) {B : Set I} {exc : I → Option ℕ}
    (h : AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2))
    (he : ∀ i ∈ B, exc i = none) (hb : B.ncard = headRank K y) :
    (Finset.univ.filter (fun i => exc i ≠ none)).card = Fintype.card I - headRank K y := by
  refine le_antisymm ?_ (omissionsLowerBound y h)
  have hs : ↑(Finset.univ.filter (fun i => exc i ≠ none)) ⊆ Bᶜ :=
    fun i hi hB => (Finset.mem_filter.mp hi).2 (he i hB)
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset, Set.ncard_compl B, Nat.card_eq_fintype_card, hb] at hc
  exact hc

/-- A prescribed basis of initial values over all the differences can be
protected while attaining the minimum. -/
theorem optimalOmissionsProtecting (y : I → ℕ → L) (B : Set I)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)))
    (ha : AlgebraicIndependent (differenceField K y) (fun i : B => y i.val 0))
    (hb : B.ncard = headRank K y) :
    ∃ exc : I → Option ℕ, (∀ i ∈ B, exc i = none) ∧
      AlgebraicIndependent K (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) ∧
      (Finset.univ.filter (fun i => exc i ≠ none)).card = Fintype.card I - headRank K y := by
  obtain ⟨exc, he, hi⟩ := chooseProtected y B h ha
  exact ⟨exc, he, hi, countOfProtected y hi he hb⟩

/-- Existence of an optimal omission scheme, including empty row sets. -/
theorem optimalOmissions (y : I → ℕ → L)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) :
    ∃ exc : I → Option ℕ,
      AlgebraicIndependent K (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) ∧
      (Finset.univ.filter (fun i => exc i ≠ none)).card = Fintype.card I - headRank K y := by
  obtain ⟨B, ha, hb⟩ := headBasis K y
  obtain ⟨exc, _, he⟩ := optimalOmissionsProtecting y B h ha hb
  exact ⟨exc, he⟩

/-- The maximum of the finite nullities is attained on a finite rectangle. -/
theorem maximumNullity (y : I → ℕ → L)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) :
    let M := labelled K (Function.uncurry y)
    let d : ℕ∞ := ↑(Fintype.card I - headRank K y : ℕ)
    (∀ T : Set (I × ℕ), T.Finite → T.encard - M.eRk T ≤ d) ∧
      ∃ n : ℕ, let T := (univ : Set I) ×ˢ Iio (n + 1)
               T.encard - M.eRk T = d := by
  intro M d
  obtain ⟨exc, he, hc⟩ := optimalOmissions y h
  obtain ⟨n, hn⟩ := rectangleBound K y
  have hd : M.Indep {p : I × ℕ | exc p.1 = some p.2}ᶜ := labelledIndependent.mpr he
  have hall (T : Set (I × ℕ)) : T.encard - M.eRk T ≤ d := by
    have ht := boundDeficiency hd T
    rwa [omissionsCount, hc] at ht
  exact ⟨fun T _ => hall T, n, le_antisymm (hall _) hn⟩

end TailProof

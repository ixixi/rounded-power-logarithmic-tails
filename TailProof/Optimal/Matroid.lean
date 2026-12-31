module

public import TailProof.Optimal.Protected
public import TailProof.Protected.Matroid

/-! # The matroid of protected rows and optimal extensions -/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I K L : Type} [Field K] [Field L] [Algebra K L] (y : I → ℕ → L)

theorem headRank_univ (K : Type) [Field K] [Algebra K L] :
    headRank K (fun i : (univ : Set I) => y i.val) = headRank K y := by
  have he : range (fun p : ↥(univ : Set I) × ℕ => y p.1.val p.2 - y p.1.val (p.2 + 1)) =
      range (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) := by
    ext x
    constructor
    · rintro ⟨⟨i, r⟩, rfl⟩
      exact ⟨(i.val, r), rfl⟩
    · rintro ⟨⟨i, r⟩, rfl⟩
      exact ⟨(⟨i, trivial⟩, r), rfl⟩
  have ha : range (fun i : (univ : Set I) => y i.val 0) = range (fun i => y i 0) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, trivial⟩, rfl⟩
  unfold headRank differenceField
  rw [he, ha]

/-- The independence system defined by actual omission schemes is a
matroid. Its rank is the minimum of the restricted initial ranks over
all supersets. -/
theorem protectionMatroid [Finite I]
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) :
    ∃ M : Matroid I, M.E = univ ∧
      (∀ P : Set I, M.Indep P ↔ ∃ exc : I → Option ℕ, (∀ i ∈ P, exc i = none) ∧
        AlgebraicIndependent K
          (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2)) ∧
      (∀ P : Set I, (M.eRk P).toNat = ⨅ A : {A : Set I // P ⊆ A},
        headRank K (fun i : A.val => y i.val)) ∧
      (M.eRk univ).toNat = headRank K y := by
  let t := fun A : Set I => headRank K (fun i : A => y i.val)
  have ht : ∀ A, t A ≤ A.ncard := fun A => headRank_subset_le y K A (toFinite _)
  have hs : ∀ A B, t (A ∩ B) + t (A ∪ B) ≤ t A + t B := headRank_submodular y h
  refine ⟨protectedMatroid t ht hs, protectedMatroid_ground t ht hs, ?_,
    protectedMatroid_rk t ht hs, (protectedMatroid_rk_univ t ht hs).trans (headRank_univ y K)⟩
  intro P
  rw [protectedMatroid_indep_iff, protectionCriterion y K P h]
  exact ⟨fun H A _ => H A, fun H A => H A (toFinite _)⟩

/-- Every feasible protection request can be met at the global minimum
number of omissions. -/
theorem optimalProtection [Fintype I] (P : Set I)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)))
    (hp : ∀ A : Set I, (P ∩ A).ncard ≤ headRank K (fun i : A => y i.val)) :
    ∃ exc : I → Option ℕ, (∀ i ∈ P, exc i = none) ∧
      AlgebraicIndependent K (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) ∧
      (Finset.univ.filter (fun i => exc i ≠ none)).card = Fintype.card I - headRank K y := by
  obtain ⟨M, hm, hi, _, hr⟩ := protectionMatroid y h
  have hind := (hi P).mpr ((protectionCriterion y K P h).mpr (fun A _ => hp A))
  obtain ⟨B, hb, hpb⟩ := hind.exists_isBase_superset
  obtain ⟨exc, he, hd⟩ := (hi B).mp hb.indep
  have hc := hb.isBasis_ground.eRk_eq_encard
  rw [hm] at hc
  rw [hc] at hr
  exact ⟨exc, fun i hpi => he i (hpb hpi), hd, countOfProtected y hd he hr⟩

end TailProof

module

public import TailProof.Optimal.Exact
public import TailProof.Ordered.Final

/-! # Minimum omissions for a common choice at all thresholds -/

public section

open Set OrbitProof

namespace TailProof

/-- At the first threshold every retained label is included. -/
theorem orderedAtOne (R : Set J) (K : IntermediateField k ℂ)
    {exc : R → Option ℕ}
    (h : AlgebraicIndependent K (orderedLogs R exc 1)) :
    AlgebraicIndependent K (fun p : {p : R × ℕ // exc p.1 ≠ some p.2} =>
      (Y p.val.1.val p.val.2 : ℂ)) := by
  let f : {p : R × ℕ // exc p.1 ≠ some p.2} → OrderedKept R exc 1 := fun p =>
    ⟨p.val, p.property, Nat.mul_pos p.val.1.val.property.1 (pow_pos (by decide) _)⟩
  exact h.comp f (fun _ _ e => Subtype.ext (congrArg (fun q : OrderedKept R exc 1 => q.val) e))

/-- The initial rank for the first threshold uses the full logarithmic
field, independently of which rows supplied the differences. -/
theorem headRank_eq_allLogs (R : Set J) (K : IntermediateField k ℂ) :
    headRank ↥(K ⊔ logField R 1) (fun i : R => fun r => (Y i.val r : ℂ)) =
      let H := K ⊔ IntermediateField.adjoin k (algLogs : Set ℂ)
      (Algebra.trdeg H
        (IntermediateField.adjoin H (range (fun i : R => (Y i.val 0 : ℂ))))).toNat := by
  rw [sup_logField_top_eq R K]
  rfl

theorem orderedLogsOptimal (R : Set J) [Fintype R] (K : IntermediateField k ℂ)
    (hK : K ≤ orbitField) :
    ∃ exc : R → Option ℕ,
      (∀ N : ℕ, 1 ≤ N → AlgebraicIndependent ↥(K ⊔ logField R N) (orderedLogs R exc N)) ∧
      (Finset.univ.filter (fun i => exc i ≠ none)).card =
        Fintype.card R - headRank ↥(K ⊔ logField R 1) (fun i : R => fun r => (Y i.val r : ℂ)) := by
  let y := fun i : R => fun r => (Y i.val r : ℂ)
  obtain ⟨B, hb, hc⟩ := headBasis ↥(K ⊔ logField R 1) y
  obtain ⟨exc, he, hi⟩ := orderedLogsProtected R B K hK hb
  exact ⟨exc, hi, countOfProtected (K := ↥(K ⊔ logField R 1)) y
    (orderedAtOne R (K ⊔ logField R 1) (hi 1 le_rfl)) he hc⟩

/-- Minimality already follows at threshold one. -/
theorem orderedLogsLowerBound (R : Set J) [Fintype R] (K : IntermediateField k ℂ)
    {exc : R → Option ℕ}
    (hi : AlgebraicIndependent ↥(K ⊔ logField R 1) (orderedLogs R exc 1)) :
    let H := K ⊔ IntermediateField.adjoin k (algLogs : Set ℂ)
    Fintype.card R - (Algebra.trdeg H
      (IntermediateField.adjoin H (range (fun i : R => (Y i.val 0 : ℂ))))).toNat ≤
        (Finset.univ.filter (fun i => exc i ≠ none)).card := by
  have h := omissionsLowerBound (K := ↥(K ⊔ logField R 1))
    (fun i : R => fun r => (Y i.val r : ℂ)) (orderedAtOne R (K ⊔ logField R 1) hi)
  rw [headRank_eq_allLogs] at h
  exact h

/-- A common choice attains this minimum and still gives joint independence
with every representative product at every positive threshold. -/
theorem orderedJointOptimal (R : Set J) [Fintype R] :
    let H := orbitField ⊔ IntermediateField.adjoin k (algLogs : Set ℂ)
    ∃ exc : R → Option ℕ,
      (∀ N : ℕ, 1 ≤ N →
        AlgebraicIndependent (mixedField R N) (orderedLogs R exc N) ∧
        AlgebraicIndependent (logField R N) (orderedFamily R exc N)) ∧
      (Finset.univ.filter (fun i => exc i ≠ none)).card = Fintype.card R -
        (Algebra.trdeg H
          (IntermediateField.adjoin H (range (fun i : R => (Y i.val 0 : ℂ))))).toNat := by
  obtain ⟨exc, hi, hc⟩ := orderedLogsOptimal R orbitField le_rfl
  rw [headRank_eq_allLogs] at hc
  exact ⟨exc, fun N hN => ⟨hi N hN, appendRepresentatives R exc N (hi N hN)⟩, hc⟩

end TailProof

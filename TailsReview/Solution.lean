module

public import TailProof

/-! Joint tails in the explicit normalization of the comparison statement. -/

public section

namespace TailsReview

theorem joint_tails :
    let γ : ℝ := (3 + Real.sqrt 5) / 2
    let M : ℕ → ℝ := fun m =>
      ∏' j : ℕ, (↑(⌊γ ^ (m * 5 ^ j)⌋ : ℤ) : ℝ) / γ ^ (m * 5 ^ j)
    let J : Type := {d : ℕ // 0 < d ∧ ¬ (5 ∣ d)}
    ∃ exc : J → Option ℕ,
      let R : Type := {p : J × ℕ // exc p.1 ≠ some p.2}
      AlgebraicIndependent (algebraicClosure ℚ ℂ)
        (Sum.elim (fun d : J => (M d.val : ℂ))
          (fun t : R => (Real.log (M (t.val.1.val * 5 ^ t.val.2)) : ℂ))) := by
  obtain ⟨exc, _, _, independent⟩ := TailProof.joint
  exact ⟨exc, independent⟩

end TailsReview

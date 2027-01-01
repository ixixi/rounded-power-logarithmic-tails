module

public import Mathlib

/-!
# Joint independence of products and logarithmic tails

For each positive d prime to five, keep the product M d. In the row
of real logarithms of M (d · 5^r), starting at r = 0, omit at most
one entry. One simultaneous choice of omissions makes all the retained
products and logarithms algebraically independent over the algebraic
numbers in ℂ. The two types of labels remain distinct.

This is the joint assertion over the algebraic numbers in Theorem 1.1.
The proof library also establishes
convergence and strict positivity of the products at positive indices.
-/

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
  sorry

end TailsReview

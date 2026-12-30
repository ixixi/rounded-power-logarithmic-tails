module

public import Mathlib

/-! Real products, row labels and coefficient fields. -/

@[expose] public noncomputable section

namespace TailProof

def γ : ℝ := (3 + Real.sqrt 5) / 2

def α : ℝ := γ⁻¹

def B (m : ℕ) : ℤ := ⌊γ ^ m⌋

def a (m : ℕ) : ℝ := (B m : ℝ) / γ ^ m

def M (m : ℕ) : ℝ := ∏' j : ℕ, a (m * 5 ^ j)

abbrev J := {d : ℕ // 0 < d ∧ ¬ (5 ∣ d)}

def X (d : J) (r : ℕ) : ℝ := M (d.val * 5 ^ r)

def Y (d : J) (r : ℕ) : ℝ := Real.log (X d r)

abbrev k := algebraicClosure ℚ ℂ

abbrev K0 := IntermediateField.adjoin k (Set.range (fun d : J => (M d.val : ℂ)))

end TailProof

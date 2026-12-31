module

public import TailProof.Products.Basic

/-! Labels for a common choice of omissions across all thresholds. -/

@[expose] public noncomputable section

namespace TailProof

/-- A retained vertex whose every incident edge has number at least `N`. -/
abbrev OrderedKept (R : Set J) (exc : R → Option ℕ) (N : ℕ) :=
  {p : R × ℕ // exc p.1 ≠ some p.2 ∧ N ≤ p.1.val.val * 5 ^ (p.2 - 1)}

/-- The selected logarithms at a threshold. -/
def orderedLogs (R : Set J) (exc : R → Option ℕ) (N : ℕ) :
    OrderedKept R exc N → ℂ :=
  fun p => (Y p.val.1.val p.val.2 : ℂ)

/-- All representative products and the selected logarithms in the given rows. -/
def orderedFamily (R : Set J) (exc : R → Option ℕ) (N : ℕ) :
    J ⊕ OrderedKept R exc N → ℂ :=
  Sum.elim (fun d : J => (M d.val : ℂ)) (orderedLogs R exc N)

end TailProof

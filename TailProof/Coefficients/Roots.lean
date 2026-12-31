module

public import TailProof.Coefficients.Basic
public import TailProof.Norm.Root

/-! A coefficient criterion for membership in the growing fields. -/

public section

namespace TailProof

/-- Every logarithm of a nonzero root passes the same test on the two outer coefficients. -/
theorem root_mem_logField (R : Set J) {N : ℕ} (hN : 3 ≤ N)
    {z : ℂ} {f : Polynomial ℤ} (hirr : Irreducible f)
    (h : Polynomial.aeval (Complex.exp z) f = 0)
    (h₁ : f.leadingCoeff.natAbs < 6 * N - 1) (h₀ : (f.coeff 0).natAbs < 6 * N - 1) :
    z ∈ logField R N := by
  let w : algLogs := ⟨z, mem_algLogs.mpr
    ((show IsAlgebraic ℤ (Complex.exp z) from ⟨f, hirr.ne_zero, h⟩).extendScalars
      (IsFractionRing.injective ℤ ℚ))⟩
  refine normSupport_mem_logField R hN w ?_
  intro p hp hpl
  exact logVal_root hirr h p (h₁.trans_le hpl) (h₀.trans_le hpl)

end TailProof

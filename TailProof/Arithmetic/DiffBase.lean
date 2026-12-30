module

public import TailProof.Arithmetic.DiffPeriod
public import TailProof.Arithmetic.LogIndependent

/-! The logarithm theorem applied to every positive-index floor factor. -/

public section

namespace TailProof

theorem logFactorAI : AlgebraicIndependent k logFactor :=
  algebraicIndependent_realLog (fun m : PositiveIndex => a m.val)
    (fun m => a_pos m.property) (fun m => a_mem m.val) independent_logs

theorem increments :
    AlgebraicIndependent k
      (fun p : J × ℕ => (Y p.1 p.2 : ℂ) - (Y p.1 (p.2 + 1) : ℂ)) := by
  simpa only [Function.comp_def, logFactor, rowIndex, ← Complex.ofReal_sub, Y_diff] using
    logFactorAI.comp rowIndex rowIndex_injective

end TailProof

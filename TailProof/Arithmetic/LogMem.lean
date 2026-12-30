module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

/-! Periods of the real logarithms of positive algebraic numbers. -/

public section

namespace TailProof

open OAI.NumberTheory.Transcendence

theorem exp_realLog_mem {x : ℝ} (hx : 0 < x) (ha : (x : ℂ) ∈ algebraicClosure ℚ ℂ) :
    Complex.exp (Real.log x : ℂ) ∈ algebraicClosure ℚ ℂ := by
  rw [← Complex.ofReal_exp, Real.exp_log hx]
  exact ha

theorem logBridge {x : ℝ} (hx : 0 < x) (ha : (x : ℂ) ∈ algebraicClosure ℚ ℂ) :
    (Real.log x : ℂ) ∈ Curves.periodField :=
  Curves.log_mem_periodField (exp_realLog_mem hx ha)

end TailProof

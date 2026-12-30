module

public import TailProof.Arithmetic.LogMem
public import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

/-! Algebraic independence for a family of real logarithms. -/

public section

namespace TailProof

open OAI.NumberTheory.Transcendence

theorem algebraicIndependent_realLog {ι : Type*} (f : ι → ℝ)
    (hp : ∀ i, 0 < f i) (ha : ∀ i, (f i : ℂ) ∈ algebraicClosure ℚ ℂ)
    (hl : LinearIndependent ℚ (fun i => (Real.log (f i) : ℂ))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (Real.log (f i) : ℂ)) :=
  MixedTate.algebraicIndependent_logarithms ι _
    (fun i => exp_realLog_mem (hp i) (ha i)) hl

end TailProof

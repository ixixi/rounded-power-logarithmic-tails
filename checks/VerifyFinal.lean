module

import all TailsReview.Solution
import all TailProof.Arithmetic.DiffBase
import all TailProof.Arithmetic.DiffFinal
import all TailProof.Arithmetic.DiffK
import all TailProof.Arithmetic.DiffPeriod
import all TailProof.Arithmetic.LogIndependent
import all TailProof.Arithmetic.LogMem
import all TailProof.Choice.Joint
import all TailProof.Choice.Select
import all TailProof.Products.Orbit
import all TailProof.Products.Value
import all OrbitProof.Library
import all OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import all OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods
import Lean

/-! Reconstruct the principal statements without importing the comparison module.
Check that each declaration has the intended type and a proof with standard axioms. -/

open Lean TailProof OAI.NumberTheory.Transcendence OrbitProof

namespace TailProof.Check

private def expectedExplicit : Prop :=
  let g : ℝ := (3 + Real.sqrt 5) / 2
  let product : ℕ → ℝ := fun m =>
    ∏' b : ℕ, ((⌊g ^ (m * 5 ^ b)⌋ : ℤ) : ℝ) / g ^ (m * 5 ^ b)
  let rows := {d : ℕ // 0 < d ∧ ¬5 ∣ d}
  ∃ omitTime : rows → Option ℕ,
    let keeps := {p : rows × ℕ // omitTime p.1 ≠ some p.2}
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim (fun d : rows => (product d.val : ℂ))
        (fun p : keeps => (Real.log (product (p.val.1.val * 5 ^ p.val.2)) : ℂ)))

private def expectedStrong : Prop :=
  ∃ exc : J → Option ℕ,
    AlgebraicIndependent orbitField (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
    AlgebraicIndependent K0 (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
    AlgebraicIndependent k (jointFamily exc)

private def expectedTimes : Prop :=
  ∀ rows : Finset J, ∃ bad : Finset ℕ, bad.card ≤ rows.card ∧
    (∀ t ∉ bad, AlgebraicIndependent k (atTime rows t) ∧
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (atTime rows t))) =
        2 * (rows.card : Cardinal)) ∧
    ∃ t ≤ rows.card, t ∉ bad

private def expectedSupport : Prop :=
  ∀ rows : Finset J,
    let N := labelled K0 (rowLogs rows)
    ∃ A : Set (rows × ℕ), A.Finite ∧
      (∀ T : Set (rows × ℕ), T.Finite → T.encard - N.eRk T ≤ A.encard - N.eRk A) ∧
      A.encard - N.eRk A ≤ rows.card ∧
      (∀ B, Disjoint A B → N.eRk (A ∪ B) = N.eRk A + B.encard) ∧
      AlgebraicIndepOn (IntermediateField.adjoin K0 (rowLogs rows '' A)) (rowLogs rows) Aᶜ ∧
      ∀ C, N.IsCircuit C → C ⊆ A

private def expectedValues : Prop :=
  AlgebraicIndependent k (fun d : J => (M d.val : ℂ))

private def expectedDifferences : Prop :=
  AlgebraicIndependent K0
    (fun t : J × ℕ => (Y t.1 t.2 : ℂ) - (Y t.1 (t.2 + 1) : ℂ))

private def expectedChoice : Prop :=
  AlgebraicIndependent k ![(M 1 : ℂ), (Real.log (M 1) : ℂ)] ∨
  AlgebraicIndependent k ![(M 5 : ℂ), (Real.log (M 5) : ℂ)]

private def expectedSeparation : Prop :=
  Curves.periodField.LinearDisjoint orbitField

private def expectedLog : Prop :=
  ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
    LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

private def expectedPeriod : Prop :=
  ∀ {z : ℂ}, Complex.exp z ∈ algebraicClosure ℚ ℂ → z ∈ Curves.periodField

example : expectedExplicit := TailsReview.joint_tails
example : expectedStrong := joint
example : expectedTimes := commonTimes
example : expectedSupport := finiteSupport
example : expectedValues := productAI
example : expectedDifferences := differences
example : expectedChoice := oneOfTwo
example : expectedSeparation := periodSeparation
example : expectedLog := MixedTate.algebraicIndependent_logarithms
example : expectedPeriod := @Curves.log_mem_periodField

run_cmd do
  for (n, statement) in [(``TailsReview.joint_tails, ``expectedExplicit),
      (``joint, ``expectedStrong), (``commonTimes, ``expectedTimes),
      (``finiteSupport, ``expectedSupport), (``productAI, ``expectedValues),
      (``differences, ``expectedDifferences), (``oneOfTwo, ``expectedChoice),
      (``periodSeparation, ``expectedSeparation),
      (``MixedTate.algebraicIndependent_logarithms, ``expectedLog),
      (``Curves.log_mem_periodField, ``expectedPeriod)] do
    let ci ← getConstInfo n
    let some expected := (← getConstInfo statement).value? | throwError "No type for {n}"
    let hasType ← Elab.Command.liftTermElabM do
      let ty := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
      Meta.withTransparency .reducible (Meta.isDefEq ty expected)
    unless hasType do throwError "Type mismatch for {n}: {ci.type}"
    let some _ := ci.value? (allowOpaque := true) | throwError "No proof for {n}"
    let axs ← collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Disallowed dependency {a} for {n}"
    logInfo m!"Checked {n} against {statement}, using {axs}"

  for (n, inputs) in [(``TailsReview.joint_tails, [``joint]),
      (``joint, [``joint_over_orbit, ``periodSeparation, ``logFactorAI]),
      (``joint_over_orbit, [``retained, ``productAI, ``independent_differences, ``K0_le_orbitField]),
      (``periodSeparation, [``periodST]),
      (``independent_differences, [``logFactor_mem, ``independent_over_disjoint]),
      (``logFactor_mem, [``logBridge]), (``logBridge, [``Curves.log_mem_periodField]),
      (``logFactorAI, [``algebraicIndependent_realLog, ``independent_logs]),
      (``algebraicIndependent_realLog, [``MixedTate.algebraicIndependent_logarithms]),
      (``independent_logs, [``independent_factors]),
      (``independent_factors, [``independent_integer_parts, ``cancel_unit]),
      (``independent_integer_parts, [``newPrime]),
      (``K0_le_orbitField, [``product_mem_field]),
      (``product_mem_field, [``productOrbit]),
      (``retained, [``choose]),
      (``choose, [``independentEndpoints, ``omittedTimes]),
      (``independentEndpoints, [``finiteEndpoints]),
      (``productAI, [``productAI_rat]),
      (``productAI_finite, [``Products.norm_descent, ``Products.rank_deficiency, ``Products.auxiliary_limit]),
      (``commonTimes, [``joint, ``times]), (``oneOfTwo, [``joint, ``firstPair]),
      (``finiteSupport, [``joint, ``support])] do
    let some body := (← getConstInfo n).value? (allowOpaque := true)
      | throwError "No proof for {n}"
    for input in inputs do
      unless body.getUsedConstants.contains input do
        throwError "Missing direct reference from {n} to {input}"
      logInfo m!"Dependency {n} uses {input}"

set_option pp.all true in
#check TailsReview.joint_tails
#print axioms TailsReview.joint_tails
#print TailsReview.joint_tails
#print TailProof.joint
#print TailProof.logFactorAI
#print OrbitProof.periodSeparation
#print MixedTate.algebraicIndependent_logarithms
#print Curves.log_mem_periodField

end TailProof.Check

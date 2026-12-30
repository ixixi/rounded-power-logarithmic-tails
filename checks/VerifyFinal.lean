module

import all TailsReview.Solution
import all TailProof.Arithmetic.DiffBase
import all TailProof.Arithmetic.DiffFinal
import all TailProof.Arithmetic.DiffK
import all TailProof.Arithmetic.DiffPeriod
import all TailProof.Arithmetic.LogIndependent
import all TailProof.Arithmetic.LogMem
import all TailProof.Arithmetic.PrimeBounds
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

private def expectedHalf : Prop :=
  α < (1 / 2 : ℝ)

private def expectedTwice : Prop :=
  ∀ {q : ℕ}, q.Prime → 8 ≤ (12 * q).totient

private def expectedDivisor : Prop :=
  ∀ {m : ℕ}, 3 ≤ m → Even m → ∃ q : ℕ, q.Prime ∧ q ∣ m / 2 ∧
    (12 * q).totient ∣ (6 * m).totient ∧ 8 ≤ (12 * q).totient

private def expectedEven : Prop :=
  ∀ {m : ℕ}, 3 ≤ m → Even m → 8 ≤ (6 * m).totient

private def expectedLargest : Prop :=
  ∀ {p n : ℕ}, 2 < n → p.Prime → Odd p → p ∣ (cycloInt n).natAbs → p ∣ n →
    IsGreatest {q : ℕ | q.Prime ∧ q ∣ n} p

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
example : expectedHalf := @alpha_lt_half
example : expectedTwice := @totient_twelve_mul
example : expectedDivisor := @even_totient_witness
example : expectedEven := @totient_six_mul_even
example : expectedLargest := @odd_exception_largest
example : expectedLog := MixedTate.algebraicIndependent_logarithms
example : expectedPeriod := @Curves.log_mem_periodField

open Filter NumberField

/- Recover the chain of inequalities from the divisor witness in section 4. -/
private theorem evenChain {m : ℕ} (hm : 3 ≤ m) (he : Even m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m / 2 ∧ (12 * q).totient ∣ (6 * m).totient ∧
      (12 * q).totient ≤ (6 * m).totient ∧ 8 ≤ (12 * q).totient ∧
      ((6 * m).totient : ℤ) + 1 < cycloInt (6 * m) := by
  obtain ⟨q, hq, hdiv, hd, hl⟩ := even_totient_witness hm he
  have hs := Nat.le_of_dvd (Nat.totient_pos.mpr (show 0 < 6 * m by omega)) hd
  refine ⟨q, hq, hdiv, hd, hs, hl, ?_⟩
  have hg := golden_bound _ ((show 6 ≤ 8 by decide).trans (hl.trans hs))
  have h : (((6 * m).totient : ℕ) : ℝ) + 1 < (cycloInt (6 * m) : ℝ) := by
    rw [cycloInt_real (by omega)]
    exact hg.trans_le (mul_le_mul_of_nonneg_left (cycloFactor_lower _ (by omega))
      (pow_pos Real.goldenRatio_pos _).le)
  exact_mod_cast h

/- Specialize the definition of the input field in the exact quantifier order
of section 2, with one polynomial, one variable in each block and denominator one. -/
private theorem unfoldCondition (x : ℂ) (F : IntermediateField ℚ ℂ)
    [NumberField F] [IsGalois ℚ F] {C : ℝ} (hC : 0 < C) (D : ℕ)
    (h : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ A : ℝ, 1 ≤ A →
      ∃ (P : MvPolynomial (Unit ⊕ Unit) F) (B : ℝ),
        MvPolynomial.weightedTotalDegree (Sum.elim (fun _ => 1) (fun _ => 0)) P ≤ D ∧
        ∀ᶠ N : ℕ in atTop, ∃ y z : F,
          (z : ℂ) ≠ 0 ∧ IsIntegral ℤ (z : ℂ) ∧ IsIntegral ℤ (z : ℂ)⁻¹ ∧
          absLogHeight₁ (z : ℂ) ≤ B * N ∧ absLogHeight₁ (y : ℂ) ≤ C * σ * N ∧
          ‖x - (MvPolynomial.eval (Sum.elim (fun _ => y) (fun _ => z)) P : F)‖ ≤ Real.exp (-A * N)) :
    x ∈ orbitField := by
  refine mem_orbitField.mpr ⟨F, inferInstance, inferInstance, 1, by decide, Unit,
    inferInstance, D, C, hC, ?_⟩
  intro σ hσ hσ' A hA
  obtain ⟨P, B, hd, he⟩ := h σ hσ hσ' A hA
  let U := MvPolynomial.weightedTotalDegree (Sum.elim (fun _ => 0) (fun _ => 1)) P
  let f : Formula F Unit Unit Unit := ⟨1, fun _ => P⟩
  rw [eventually_atTop] at he
  obtain ⟨n, hn⟩ := he
  choose! y z h using hn
  refine ⟨Unit, Unit, inferInstance, inferInstance, U, fun _ => f, fun _ => (),
    fun N _ => y N, fun N _ => z N, fun _ => ⟨BiBound.one, fun _ => ⟨hd, le_rfl⟩⟩, ?_, ?_⟩
  · intro _
    refine Or.inl ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop n] with N hN
    obtain ⟨hz, hz', hi, hc, _⟩ := h N hN
    exact ⟨⟨hz, 0, by simpa, by simpa⟩, hc⟩
  · filter_upwards [eventually_ge_atTop n] with N hN
    obtain ⟨_, _, _, _, hy, he⟩ := h N hN
    refine ⟨fun _ => hy, by simp [f], fun _ => ?_⟩
    simpa [f, norm_sub_rev] using he

run_cmd do
  for n in [``unfoldCondition, ``evenChain] do
    let axs ← collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Disallowed dependency {a} for {n}"
    logInfo m!"Specialization {n} uses {axs}"

  for (n, statement) in [(``TailsReview.joint_tails, ``expectedExplicit),
      (``joint, ``expectedStrong), (``commonTimes, ``expectedTimes),
      (``finiteSupport, ``expectedSupport), (``productAI, ``expectedValues),
      (``differences, ``expectedDifferences), (``oneOfTwo, ``expectedChoice),
      (``alpha_lt_half, ``expectedHalf),
      (``totient_twelve_mul, ``expectedTwice),
      (``even_totient_witness, ``expectedDivisor),
      (``totient_six_mul_even, ``expectedEven),
      (``odd_exception_largest, ``expectedLargest),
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
      (``alpha_lt_half, [``gamma_add_alpha]),
      (``totient_twelve_mul, [``Nat.totient_mul_of_prime_of_dvd, ``Nat.totient_mul_of_prime_of_not_dvd]),
      (``even_totient_witness, [``totient_twelve_mul]),
      (``totient_six_mul_even, [``even_totient_witness]),
      (``odd_exception_largest, [``cyclo_order_divides_pm]),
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

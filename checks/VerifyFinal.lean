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
import all TailProof.Coefficients.Basic
import all TailProof.Coefficients.Boundary
import all TailProof.Coefficients.Decomposition
import all TailProof.Coefficients.Final
import all TailProof.Coefficients.Primes
import all TailProof.Coefficients.Roots
import all TailProof.Coefficients.Triangular
import all TailProof.Deficit.Disjoint
import all TailProof.Deficit.Growing
import all TailProof.Deficit.Rank
import all TailProof.Deficit.Schedule
import all TailProof.Deficit.Sharp
import all TailProof.Deficit.Split
import all TailProof.Deficit.Stabilization
import all TailProof.Deficit.Stable
import all TailProof.Deficit.Total
import all TailProof.Deficit.Triangular
import all TailProof.Five.Final
import all TailProof.Five.Pair
import all TailProof.Five.Triple
import all TailProof.Norm.Log
import all TailProof.Norm.Root
import all TailProof.Norm.Value
import all TailProof.Optimal.Bound
import all TailProof.Optimal.Compact
import all TailProof.Optimal.Exact
import all TailProof.Optimal.Finite
import all TailProof.Optimal.Growing
import all TailProof.Optimal.Matroid
import all TailProof.Optimal.Protected
import all TailProof.Optimal.Rank
import all TailProof.Ordered.Basic
import all TailProof.Ordered.Final
import all TailProof.Ordered.Rays
import all TailProof.Ordered.Select
import all TailProof.Products.Comparisons
import all TailProof.Protected.Examples
import all TailProof.Protected.Matroid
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

/- Reconstruct the extended assertions. The quantifiers in the threshold test
place the choice of omissions before the threshold. -/
private def expectedNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : IntermediateField ℚ ℂ) [FiniteDimensional ℚ D] (x : D),
    normVal p (x : ℂ) = (padicValRat p (Algebra.norm ℚ x) : ℚ) / Module.finrank ℚ D

private def expectedRoot : Prop :=
  ∀ (R : Set J) {N : ℕ}, 3 ≤ N →
    ∀ {z : ℂ} {f : Polynomial ℤ}, Irreducible f → Polynomial.aeval (Complex.exp z) f = 0 →
      f.leadingCoeff.natAbs < 6 * N - 1 → (f.coeff 0).natAbs < 6 * N - 1 → z ∈ logField R N

private def expectedPrime : Prop :=
  ∀ m : PositiveIndex, ∃ p : ℕ, p.Prime ∧ p ∣ (B m.val).natAbs ∧
    (∀ j : PositiveIndex, j.val < m.val → ¬p ∣ (B j.val).natAbs) ∧
    (m.val = 1 → p = 2) ∧ (m.val = 2 → p = 3) ∧
    (3 ≤ m.val → p ∣ (cycloInt (6 * m.val)).natAbs ∧ ¬p ∣ 6 * m.val)

private def expectedLogDifferences : Prop :=
  ∀ (R : Set J) (C : IntermediateField k ℂ), C ≤ orbitField →
    AlgebraicIndependent ↥(C ⊔ logField R 1)
      (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2 + 1) : ℂ))

private def expectedThresholds : Prop :=
  ∀ R : Set J, ∃ exc : R → Option ℕ, ∀ N : ℕ, 1 ≤ N →
    AlgebraicIndependent (mixedField R N) (orderedLogs R exc N) ∧
    AlgebraicIndependent (logField R N) (orderedFamily R exc N)

private def expectedFive : Prop :=
  ∃ m : ℕ, (m = 1 ∨ m = 5) ∧
    AlgebraicIndependent k ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ),
      (M m : ℂ), (Real.log (M m) : ℂ)] ∧
    ∀ u z : ℂ, u ≠ 0 → IsIntegral ℤ u → IsIntegral ℤ u⁻¹ →
      Complex.exp z = u * (M m : ℂ) →
      AlgebraicIndependent k ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ),
        u * (M m : ℂ), z]

private def expectedDeficit : Prop :=
  ∀ (R : Finset J) (T : Finset ℕ), ∑ t ∈ T, timeDeficit k R t ≤ R.card

private def expectedSharp : Prop :=
  ∀ (R : Finset J) (T : Finset ℕ),
    ∑ t ∈ T, timeDeficit k R t ≤
      R.card - headRank (representativeField R) (fun d : R => fun r => (Y d.val r : ℂ))

private def expectedGrowingDeficit : Prop :=
  ∀ (R : Finset J) (h : R.Nonempty) (T : Finset ℕ),
    ∑ t ∈ T, timeDeficit (logField R ((R.min' h).val * 5 ^ (t - 1))) R t ≤
      R.card - headRank ↥(representativeField R ⊔ logField R 1)
        (fun d : R => fun r => (Y d.val r : ℂ))

private def expectedMinimum : Prop :=
  ∀ (R : Set J) [Fintype R],
    let H := orbitField ⊔ IntermediateField.adjoin k (algLogs : Set ℂ)
    ∃ exc : R → Option ℕ,
      (∀ N : ℕ, 1 ≤ N →
        AlgebraicIndependent (mixedField R N) (orderedLogs R exc N) ∧
        AlgebraicIndependent (logField R N) (orderedFamily R exc N)) ∧
      (Finset.univ.filter (fun i => exc i ≠ none)).card = Fintype.card R -
        (Algebra.trdeg H
          (IntermediateField.adjoin H (Set.range (fun i : R => (Y i.val 0 : ℂ))))).toNat

private def expectedNecessary : Prop :=
  ∀ (R : Set J) [Fintype R] (K : IntermediateField k ℂ) {exc : R → Option ℕ},
    AlgebraicIndependent ↥(K ⊔ logField R 1) (orderedLogs R exc 1) →
    let H := K ⊔ IntermediateField.adjoin k (algLogs : Set ℂ)
    Fintype.card R - (Algebra.trdeg H
      (IntermediateField.adjoin H (Set.range (fun d : R => (Y d.val 0 : ℂ))))).toNat ≤
        (Finset.univ.filter (fun d => exc d ≠ none)).card

private def expectedOptimal : Prop :=
  ∀ {I K L : Type} [Field K] [Field L] [Algebra K L] [Fintype I] (y : I → ℕ → L),
    AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2+1)) →
    ∃ exc : I → Option ℕ, AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) ∧
      (Finset.univ.filter (fun d => exc d ≠ none)).card = Fintype.card I - headRank K y

private def expectedProtect : Prop :=
  ∀ {I L : Type} [Field L] (y : I → ℕ → L) (K : Type) [Field K] [Algebra K L]
    (P : Set I), AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2+1)) →
    ((∃ exc : I → Option ℕ, (∀ i ∈ P, exc i = none) ∧ AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2)) ↔
      ∀ A : Set I, A.Finite → (P ∩ A).ncard ≤ headRank K (fun d : A => y d.val))

private def expectedStable : Prop :=
  ∀ (R : Finset J) (C : IntermediateField k ℂ), C ≤ orbitField →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset (R × ℕ),
      Algebra.trdeg ↥(C ⊔ logField R N)
        (IntermediateField.adjoin ↥(C ⊔ logField R N) (rowLogs R '' (S : Set (R × ℕ)))) =
        ((lateAt N S).card : Cardinal) + finalHeadRank R C (earlyRows N S)

private def expectedStableProducts : Prop :=
  ∀ R : Finset J, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset (R × ℕ),
    Algebra.trdeg (logField R N) (IntermediateField.adjoin (logField R N)
      (Set.range (representatives R) ∪ rowLogs R '' (S : Set (R × ℕ)))) =
      (R.card : Cardinal) + ((lateAt N S).card +
        finalHeadRank R (representativeField R) (earlyRows N S))

/- Expand all labels and both fields in the assertion for growing coefficients.
The powers use natural subtraction, including at times zero and one. -/
private theorem unfoldThresholds (R : Set J) :
    ∃ exc : R → Option ℕ, ∀ N : ℕ, 1 ≤ N →
      let P := {p : R × ℕ // exc p.1 ≠ some p.2 ∧ N ≤ p.1.val.val * 5 ^ (p.2 - 1)}
      let y := fun p : P => (Real.log (M (p.val.1.val.val * 5 ^ p.val.2)) : ℂ)
      let L := IntermediateField.adjoin k
        (algLogs.subtype '' {z : algLogs | ∀ i : R × ℕ,
          N ≤ i.1.val.val * 5 ^ i.2 →
            normVal (factorPrime (rowFactor i)) (Complex.exp z) = 0})
      AlgebraicIndependent ↥(orbitField ⊔ L) y ∧
      AlgebraicIndependent L (Sum.elim (fun d : J => (M d.val : ℂ)) y) :=
  orderedJoint R

private theorem unfoldDeficit (R : Finset J) (T : Finset ℕ) :
    ∑ t ∈ T, (2 * R.card - (Algebra.trdeg k
      (IntermediateField.adjoin k (Set.range (Sum.elim
        (fun d : R => (M (d.val.val * 5 ^ t) : ℂ))
        (fun d : R => (Real.log (M (d.val.val * 5 ^ t)) : ℂ)))))).toNat) ≤ R.card :=
  totalDeficit R T

private theorem unfoldStable (R : Finset J) (C : IntermediateField k ℂ) (hC : C ≤ orbitField) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset (R × ℕ),
      let U := C ⊔ IntermediateField.adjoin k {z : ℂ | Complex.exp z ∈ k}
      let T := S.filter (fun p => 5 * N ≤ p.1.val.val * 5 ^ p.2)
      let A := Prod.fst '' ((S : Set (R × ℕ)) \ (T : Set (R × ℕ)))
      let H := C ⊔ logField R N
      Algebra.trdeg H (IntermediateField.adjoin H
        ((fun p : R × ℕ => (Y p.1.val p.2 : ℂ)) '' (S : Set (R × ℕ)))) =
      (T.card : Cardinal) + Algebra.trdeg U
        (IntermediateField.adjoin U ((fun i : R => (Y i.val 0 : ℂ)) '' A)) :=
  stableRank R C hC

private def expectedSingle : Prop :=
  ∀ R : Set J, ∃ exc : R → Option ℕ, ∀ d : R, (exc d ≠ some 0 ∨ exc d ≠ some 1) ∧
    ∀ r, exc d ≠ some r → AlgebraicIndependent (logField R (d.val.val * 5 ^ (r - 1)))
      ![(X d.val r : ℂ), (Y d.val r : ℂ)]

private def expectedProtectionMatroid : Prop :=
  ∀ {I K L : Type} [Field K] [Field L] [Algebra K L] (y : I → ℕ → L) [Finite I],
    AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) →
    ∃ M : Matroid I, M.E = Set.univ ∧
      (∀ P : Set I, M.Indep P ↔ ∃ exc : I → Option ℕ, (∀ i ∈ P, exc i = none) ∧
        AlgebraicIndependent K
          (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2)) ∧
      (∀ P : Set I, (M.eRk P).toNat = ⨅ A : {A : Set I // P ⊆ A},
        headRank K (fun i : A.val => y i.val)) ∧
      (M.eRk Set.univ).toNat = headRank K y

private def expectedSeventeen : Prop :=
  (Real.log 17 : ℂ) ∉ logField Set.univ 3

example : expectedNorm := @normVal_eq
example : expectedRoot := @root_mem_logField
example : expectedPrime := @exists_factor_prime
example : expectedLogDifferences := @sup_differences
example : expectedThresholds := @orderedJoint
example : expectedSingle := @singleRow
example : expectedFive := @fiveIndependent
example : expectedDeficit := @totalDeficit
example : expectedSharp := @sharpDeficit
example : expectedGrowingDeficit := @growingDeficit
example : expectedMinimum := @orderedJointOptimal
example : expectedNecessary := @orderedLogsLowerBound
example : expectedOptimal := @optimalOmissions
example : expectedProtect := @protectionCriterion
example : expectedProtectionMatroid := @protectionMatroid
example : expectedStable := @stableRank
example : expectedStableProducts := @stableRankWithProducts
example : expectedSeventeen := @log_seventeen_notMem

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
  for n in [``unfoldCondition, ``evenChain, ``unfoldThresholds, ``unfoldDeficit,
      ``unfoldStable] do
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
      (``Curves.log_mem_periodField, ``expectedPeriod),
      (``normVal_eq, ``expectedNorm),
      (``root_mem_logField, ``expectedRoot),
      (``exists_factor_prime, ``expectedPrime),
      (``sup_differences, ``expectedLogDifferences),
      (``orderedJoint, ``expectedThresholds),
      (``singleRow, ``expectedSingle),
      (``fiveIndependent, ``expectedFive),
      (``totalDeficit, ``expectedDeficit),
      (``sharpDeficit, ``expectedSharp),
      (``growingDeficit, ``expectedGrowingDeficit),
      (``orderedJointOptimal, ``expectedMinimum),
      (``orderedLogsLowerBound, ``expectedNecessary),
      (``optimalOmissions, ``expectedOptimal),
      (``protectionCriterion, ``expectedProtect),
      (``protectionMatroid, ``expectedProtectionMatroid),
      (``stableRank, ``expectedStable),
      (``stableRankWithProducts, ``expectedStableProducts),
      (``log_seventeen_notMem, ``expectedSeventeen)] do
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
      (``finiteSupport, [``joint, ``support]),
      (``exp_Y_transcendental, [``productAI, ``X_eq_mul, ``scaleIndependent]),
      (``orbitEntry_ne_zero, [``Products.factorPoly_point, ``a_pos]),
      (``normVal_mul, [``normVal_eq]),
      (``logVal_a, [``normVal_mul, ``normVal_unit, ``normVal_rat]),
      (``root_mem_logField, [``logVal_root, ``normSupport_mem_logField]),
      (``factorPrime_order, [``cyclo_order_divides_pm]),
      (``exists_factor_prime, [``cyclo_prime_outside, ``cyclo_prime_first]),
      (``logSpace_eq, [``Triangular.cut_eq, ``factorVal_zero, ``factorVal_pos]),
      (``logSpace_exhaustive, [``factorPrime_lower, ``logVal_finite]),
      (``independent_algLogs, [``periodSeparation, ``independent_over_disjoint, ``Curves.log_mem_periodField, ``MixedTate.algebraicIndependent_logarithms]),
      (``logField_productAI, [``productAI, ``product_mem_field, ``periodSeparation]),
      (``sup_differences, [``independent_algLogs, ``logSpace_compl]),
      (``orderedEndpoints, [``orderedCuts]),
      (``orderedCuts, [``finiteOrderedEndpoints]),
      (``chooseOrderedProtected, [``orderedEndpoints, ``protectedVertices]),
      (``orderedLogsProtected, [``chooseOrderedProtected, ``sup_differences, ``sup_logField_eq]),
      (``orderedJointProtected, [``orderedLogsProtected, ``appendRepresentatives]),
      (``orderedJoint, [``orderedJointProtected]),
      (``singleRow, [``orderedJoint, ``pairAtCut]),
      (``fiveIndependent, [``fiveOfPair, ``changePair, ``orderedFirstPair]),
      (``totalDeficit, [``joint, ``totalDeficit_of_slices]),
      (``sharpDeficit, [``deficitOver]),
      (``growingDeficit, [``growingDeficitOver]),
      (``growingDeficitAt, [``growingDeficitOver, ``headRank_eq_allLogs]),
      (``growingDeficitOver, [``orderedLogsOptimal, ``totalDeficit_of_slices]),
      (``optimalOmissions, [``optimalOmissionsProtecting, ``headBasis]),
      (``maximumNullity, [``rectangleBound, ``optimalOmissions]),
      (``protectionCriterion, [``rowNullity, ``simultaneousProtection]),
      (``protectionMatroid, [``protectionCriterion, ``headRank_submodular, ``protectedMatroid_rk]),
      (``orderedJointOptimal, [``orderedLogsOptimal, ``headRank_eq_allLogs, ``appendRepresentatives]),
      (``orderedLogsLowerBound, [``omissionsLowerBound, ``headRank_eq_allLogs]),
      (``stableRank, [``eventually_labelled_eq, ``late_differences, ``independentRightVertices, ``independentOverHeads, ``splitRank]),
      (``stableRankWithProducts, [``stableRank, ``trdegAdjoin_union]),
      (``orderedFirstPair, [``singleRow]),
      (``fiveOfPair, [``threeIndependent]),
      (``threeIndependent, [``MixedTate.algebraicIndependent_logarithms, ``threeLinearIndependent]),
      (``optimalProtection, [``protectionMatroid]),
      (``resampledDeficit, [``disjointDeficit, ``sampledDeficit]),
      (``deficitFrequency, [``sharpDeficit]),
      (``log_seventeen_notMem, [``late_differences, ``B_three]),
      (``mixedField_three, [``mixedField_eq, ``rowFactor_eq_diff]),
      (``log_sixteen_mem, [``smallLog_mem_logField])] do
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

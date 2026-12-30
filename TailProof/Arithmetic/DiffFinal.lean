module

public import TailProof.Arithmetic.DiffBase
public import OrbitProof.Library

/-! Joint independence and its consequences with all arithmetic inputs supplied. -/

public section

namespace TailProof

open OAI.NumberTheory.Transcendence OrbitProof Set

theorem productSeparation : Curves.periodField.LinearDisjoint K0 :=
  disjoint_products periodSeparation

theorem logFactorAI_over_products : AlgebraicIndependent K0 logFactor :=
  independent_over_disjoint productSeparation logFactor_mem logFactorAI

theorem differences :
    AlgebraicIndependent K0
      (fun p : J × ℕ => (Y p.1 p.2 : ℂ) - (Y p.1 (p.2 + 1) : ℂ)) :=
  incrementsOver logFactorAI_over_products

theorem differences_over_orbit :
    AlgebraicIndependent orbitField
      (fun p : J × ℕ => (Y p.1 p.2 : ℂ) - (Y p.1 (p.2 + 1) : ℂ)) :=
  independent_differences periodSeparation logFactorAI

/-- All products and a single global choice of logarithms. The very same
logarithms remain independent even over the perturbation field. -/
theorem joint :
    ∃ exc : J → Option ℕ,
      AlgebraicIndependent orbitField (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
      AlgebraicIndependent K0 (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
      AlgebraicIndependent k (jointFamily exc) :=
  joint_over_orbit periodSeparation logFactorAI

theorem retainedLogs :
    ∃ exc : J → Option ℕ,
      AlgebraicIndependent K0 (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
      AlgebraicIndependent k (jointFamily exc) :=
  joint_over_products productSeparation logFactorAI

theorem oneOfTwo :
    AlgebraicIndependent k ![(M 1 : ℂ), (Real.log (M 1) : ℂ)] ∨
    AlgebraicIndependent k ![(M 5 : ℂ), (Real.log (M 5) : ℂ)] := by
  obtain ⟨_, _, _, h⟩ := joint
  exact firstPair h

theorem commonTimes (rows : Finset J) :
    ∃ bad : Finset ℕ, bad.card ≤ rows.card ∧
      (∀ t ∉ bad, AlgebraicIndependent k (atTime rows t) ∧
        Algebra.trdeg k (IntermediateField.adjoin k (range (atTime rows t))) =
          2 * (rows.card : Cardinal)) ∧
      ∃ t ≤ rows.card, t ∉ bad := by
  obtain ⟨_, _, _, h⟩ := joint
  exact times h rows

theorem finiteSupport (rows : Finset J) :
    let N := labelled K0 (rowLogs rows)
    ∃ A : Set (rows × ℕ), A.Finite ∧
      (∀ T : Set (rows × ℕ), T.Finite → T.encard - N.eRk T ≤ A.encard - N.eRk A) ∧
      A.encard - N.eRk A ≤ rows.card ∧
      (∀ B, Disjoint A B → N.eRk (A ∪ B) = N.eRk A + B.encard) ∧
      AlgebraicIndepOn (IntermediateField.adjoin K0 (rowLogs rows '' A)) (rowLogs rows) Aᶜ ∧
      ∀ C, N.IsCircuit C → C ⊆ A := by
  obtain ⟨_, _, h, _⟩ := joint
  exact support h rows

end TailProof

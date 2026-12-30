module

public import TailProof.Arithmetic.DiffK
public import TailProof.Arithmetic.LogMem
public import TailProof.Products.Orbit
public import TailProof.Products.Value
public import TailProof.Choice.Support

/-! From period membership and separation to one common family of omissions. -/

public section

namespace TailProof

open OAI.NumberTheory.Transcendence OrbitProof

theorem logFactor_mem (m : PositiveIndex) : logFactor m ∈ Curves.periodField :=
  logBridge (a_pos m.property) (a_mem m.val)

theorem independent_differences {L : IntermediateField k ℂ}
    (hs : Curves.periodField.LinearDisjoint L) (hl : AlgebraicIndependent k logFactor) :
    AlgebraicIndependent L
      (fun p : J × ℕ => (Y p.1 p.2 : ℂ) - (Y p.1 (p.2 + 1) : ℂ)) :=
  incrementsOver (independent_over_disjoint hs logFactor_mem hl)

/-- The weaker separation input for the field of representatives suffices. -/
theorem joint_over_products (hs : Curves.periodField.LinearDisjoint K0)
    (hl : AlgebraicIndependent k logFactor) :
    ∃ exc : J → Option ℕ,
      AlgebraicIndependent K0 (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
      AlgebraicIndependent k (jointFamily exc) :=
  jointOfIncrements productAI (independent_differences hs hl)

/-- A single set of omissions works over both fields. -/
theorem joint_over_orbit (hs : Curves.periodField.LinearDisjoint orbitField)
    (hl : AlgebraicIndependent k logFactor) :
    ∃ exc : J → Option ℕ,
      AlgebraicIndependent orbitField (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
      AlgebraicIndependent K0 (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) ∧
      AlgebraicIndependent k (jointFamily exc) := by
  obtain ⟨exc, h⟩ := retained (independent_differences hs hl)
  let := IntermediateField.inclusion K0_le_orbitField |>.toAlgebra
  have : IsScalarTower K0 orbitField ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h0 : AlgebraicIndependent K0 (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ)) :=
    h.restrictScalars (algebraMap K0 orbitField).injective
  refine ⟨exc, h, h0, ?_⟩
  have hsum := productAI.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp h0)
  apply (algebraicIndependent_equiv (Equiv.sumComm (Kept exc) J)).mp
  have heq : jointFamily exc ∘ (Equiv.sumComm (Kept exc) J) =
      Sum.elim (fun p : Kept exc => (Y p.val.1 p.val.2 : ℂ))
        (fun d : J => (M d.val : ℂ)) := by
    funext x
    cases x <;> rfl
  rwa [heq]

end TailProof

module

public import TailProof.Five.Triple

/-! An independent pair over an intermediate field. We allow a change
of scale and of logarithm in that field before adjoining the triple. -/

public section

namespace TailProof

open MvPolynomial in
/-- Translation by constants from the coefficient field. -/
theorem translateIndependent {I K L : Type*} [Field K] [Field L] [Algebra K L]
    {z : I → L} (h : AlgebraicIndependent K z) (c : I → K) :
    AlgebraicIndependent K (fun i => z i + algebraMap K L (c i)) := by
  let u : I → MvPolynomial I K := fun i => MvPolynomial.X i + C (c i)
  let v : I → MvPolynomial I K := fun i => MvPolynomial.X i - C (c i)
  have hv : (fun i => aeval v (u i)) = MvPolynomial.X := by
    funext i
    simp [u, v]
  have hu : AlgebraicIndependent K u := by
    apply AlgebraicIndependent.of_aeval (x := v)
    rw [hv]
    exact MvPolynomial.algebraicIndependent_X I K
  simpa [u] using h.aeval_of_algebraicIndependent hu

/-- Scale the first entry and translate the second. -/
theorem changePair {L : IntermediateField k ℂ} {x y u z : ℂ}
    (h : AlgebraicIndependent L ![x, y]) (hu : u ∈ L) (hu₀ : u ≠ 0) (hz : z - y ∈ L) :
    AlgebraicIndependent L ![u * x, z] := by
  let c : L := ⟨u, hu⟩
  let t : L := ⟨z - y, hz⟩
  have hc : ∀ i, (![c, 1] : Fin 2 → L) i ≠ 0 := by
    intro i
    fin_cases i
    · exact fun e => hu₀ (congrArg Subtype.val e)
    · exact one_ne_zero
  have he : ![u * x, z] =
      fun i => ![x, y] i * algebraMap L ℂ (![c, 1] i) + algebraMap L ℂ (![0, t] i) := by
    funext i
    fin_cases i
    · change u * x = x * u + algebraMap L ℂ 0
      rw [map_zero, add_zero, mul_comm]
    · change z = y * algebraMap L ℂ 1 + (z - y)
      rw [map_one, mul_one, add_comm, sub_add_cancel]
  rw [he]
  exact translateIndependent (scaleIndependent h _ hc) _

/-- Concatenate the independent triple in the coefficient field with
a pair independent over that field. -/
theorem fiveOfPair {L : IntermediateField k ℂ} {x y : ℂ}
    (hπ : (Real.pi : ℂ) ∈ L) (hγ : (Real.log γ : ℂ) ∈ L) (h₅ : (Real.log 5 : ℂ) ∈ L)
    (h : AlgebraicIndependent L ![x, y]) :
    AlgebraicIndependent k ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ), x, y] := by
  have hs : Set.range ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ)] ⊆
      Set.range (algebraMap L ℂ) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨⟨_, hπ⟩, rfl⟩
    · exact ⟨⟨_, hγ⟩, rfl⟩
    · exact ⟨⟨_, h₅⟩, rfl⟩
  let e : Fin 2 ⊕ Fin 3 ≃ Fin 5 := (Equiv.sumComm _ _).trans finSumFinEquiv
  have he : ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ), x, y] ∘ e =
      Sum.elim ![x, y] ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ)] := by
    funext i
    rcases i with i | i <;> fin_cases i <;> rfl
  apply (algebraicIndependent_equiv e).mp
  rw [he]
  exact threeIndependent.sumElim_of_tower hs h

end TailProof

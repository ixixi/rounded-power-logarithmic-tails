module

public import TailProof.Five.Pair
public import TailProof.Ordered.Final

/-! A single index works for every algebraic unit and every branch. -/

public section

namespace TailProof

/-- The threshold of each of the first two vertices in the first row is one. -/
theorem orderedFirstPair :
    ∃ m : ℕ, (m = 1 ∨ m = 5) ∧
      AlgebraicIndependent (logField Set.univ 1) ![(M m : ℂ), (Real.log (M m) : ℂ)] := by
  let d : (Set.univ : Set J) := ⟨⟨1, by decide⟩, Set.mem_univ _⟩
  obtain ⟨_, h⟩ := singleRow Set.univ
  obtain ⟨h₀ | h₁, hp⟩ := h d
  · exact ⟨1, Or.inl rfl, hp 0 h₀⟩
  · exact ⟨5, Or.inr rfl, hp 1 h₁⟩

/-- Choose the index before choosing a unit or a logarithm of the scaled product. -/
theorem fiveIndependent :
    ∃ m : ℕ, (m = 1 ∨ m = 5) ∧
      AlgebraicIndependent k ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ),
        (M m : ℂ), (Real.log (M m) : ℂ)] ∧
      ∀ u z : ℂ, u ≠ 0 → IsIntegral ℤ u → IsIntegral ℤ u⁻¹ →
        Complex.exp z = u * (M m : ℂ) →
        AlgebraicIndependent k ![(Real.pi : ℂ), (Real.log γ : ℂ), (Real.log 5 : ℂ),
          u * (M m : ℂ), z] := by
  obtain ⟨m, hm, hp⟩ := orderedFirstPair
  have hπ := pi_mem_logField Set.univ 1
  have hγ := log_gamma_mem_logField Set.univ 1
  have h₅ := log_five_mem_logField Set.univ 1
  refine ⟨m, hm, fiveOfPair hπ hγ h₅ hp, ?_⟩
  intro u z hu₀ hu hi hz
  have hu' : u ∈ logField Set.univ 1 :=
    (logField Set.univ 1).algebraMap_mem ⟨u, mem_algebraicClosure_iff'.mpr hu.tower_top⟩
  have hm' := M_pos (show 0 < m by omega)
  have he : Complex.exp (z - (Real.log (M m) : ℂ)) = u := by
    rw [Complex.exp_sub, hz, ← Complex.ofReal_exp, Real.exp_log hm',
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hm'.ne')]
  have ht := unit_mem_logField Set.univ 1 (z - (Real.log (M m) : ℂ))
    (by rw [he]; exact hu) (by rw [he]; exact hi)
  exact fiveOfPair hπ hγ h₅ (changePair hp hu' hu₀ ht)

end TailProof

module

public import TailProof.Products.Floor

/-! The labelled difference family and the change of coefficient field. -/

@[expose] public noncomputable section

namespace TailProof

abbrev PositiveIndex := {m : ℕ // 0 < m}

def rowIndex (p : J × ℕ) : PositiveIndex :=
  ⟨p.1.val * 5 ^ p.2, mul_pos p.1.property.1 (by positivity)⟩

theorem rowIndex_injective : Function.Injective rowIndex := by
  rintro ⟨d,r⟩ ⟨e,s⟩ h
  have he : d.val * 5 ^ r = e.val * 5 ^ s := congrArg Subtype.val h
  have hr := d.property.1
  have hs := e.property.1
  have hf := congrArg (fun n : ℕ => n.factorization 5) he
  simp only [Nat.factorization_mul hr.ne' (by positivity : (5 : ℕ) ^ r ≠ 0),
    Nat.factorization_mul hs.ne' (by positivity : (5 : ℕ) ^ s ≠ 0),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd d.property.2,
    Nat.factorization_eq_zero_of_not_dvd e.property.2, Nat.prime_five.factorization_self,
    mul_one, zero_add] at hf
  subst s
  have hd : d = e := Subtype.ext (Nat.mul_right_cancel (by positivity) he)
  rw [hd]

open MvPolynomial in
theorem independent_iff_monomials {I R L : Type*} [Field R] [Field L] [Algebra R L]
    (v : I → L) :
    AlgebraicIndependent R v ↔ LinearIndependent R
      (fun d : I →₀ ℕ => d.prod (fun i n => v i ^ n)) := by
  let A := (aeval v : MvPolynomial I R →ₐ[R] L).toLinearMap
  have he : A ∘ (basisMonomials I R) =
      (fun d : I →₀ ℕ => d.prod (fun i n => v i ^ n)) := by
    funext d
    simp [A, aeval_monomial]
  rw [← he]
  constructor
  · intro h
    exact (basisMonomials I R).linearIndependent.map' A (LinearMap.ker_eq_bot.mpr h)
  · exact LinearMap.injective_of_linearIndependent (basisMonomials I R).span_eq

theorem independent_over_disjoint {I : Type*} {Ω L : IntermediateField k ℂ}
    {v : I → ℂ} (hsep : Ω.LinearDisjoint L) (hv : ∀ i, v i ∈ Ω)
    (hi : AlgebraicIndependent k v) : AlgebraicIndependent L v := by
  let m : (I →₀ ℕ) → Ω := fun d =>
    ⟨d.prod (fun i n => v i ^ n), Ω.prod_mem fun i _ => Ω.pow_mem (hv i) (d i)⟩
  rw [independent_iff_monomials] at hi ⊢
  have hm : LinearIndependent k m := LinearIndependent.of_comp Ω.val.toLinearMap hi
  exact hsep.linearIndependent_left hm

def logFactor (m : PositiveIndex) : ℂ := Real.log (a m.val)

theorem incrementsOver {L : IntermediateField k ℂ}
    (h : AlgebraicIndependent L logFactor) :
    AlgebraicIndependent L
      (fun p : J × ℕ => (Y p.1 p.2 : ℂ) - (Y p.1 (p.2 + 1) : ℂ)) := by
  simpa only [Function.comp_def, logFactor, rowIndex, ← Complex.ofReal_sub, Y_diff] using
    h.comp rowIndex rowIndex_injective

theorem products_le {L : IntermediateField k ℂ}
    (hm : ∀ m : ℕ, 0 < m → (M m : ℂ) ∈ L) : K0 ≤ L := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨d,rfl⟩
  exact hm _ d.property.1

end TailProof

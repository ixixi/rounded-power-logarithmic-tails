module

public import TailProof.Norm.Log

/-! The two extreme coefficients of an irreducible polynomial control the prime support. -/

@[expose] public noncomputable section

namespace TailProof

open Polynomial IntermediateField

theorem minpoly_of_int_root {x : ℂ} {f : ℤ[X]} (hirr : Irreducible f)
    (h : aeval x f = 0) :
    minpoly ℚ x = f.map (algebraMap ℤ ℚ) * C (f.leadingCoeff : ℚ)⁻¹ := by
  have hd : f.natDegree ≠ 0 := (natDegree_pos_of_aeval_root hirr.ne_zero h
    (fun n hn => Int.cast_eq_zero.mp hn)).ne'
  have hirr' : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hirr.isPrimitive hd)).mp hirr
  have h' : aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, h]
  rw [← minpoly.eq_of_irreducible hirr' h',
    leadingCoeff_map_of_injective (IsFractionRing.injective ℤ ℚ)]
  rfl

/-- The norm in the simple extension, with its sign. -/
theorem norm_of_int_root {x : ℂ} {f : ℤ[X]} (hirr : Irreducible f) (h : aeval x f = 0) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ x) =
      (-1 : ℚ) ^ f.natDegree * ((f.coeff 0 : ℚ) / (f.leadingCoeff : ℚ)) := by
  have hx : IsIntegral ℚ x :=
    ((show IsAlgebraic ℤ x from ⟨f, hirr.ne_zero, h⟩).extendScalars
      (IsFractionRing.injective ℤ ℚ)).isIntegral
  let D := ℚ⟮x⟯
  have hmin : minpoly ℚ (AdjoinSimple.gen ℚ x) = minpoly ℚ x :=
    (minpoly.algHom_eq D.val D.val.injective (AdjoinSimple.gen ℚ x)).symm
  have hl : (f.leadingCoeff : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  rw [← adjoin.powerBasis_gen hx, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    adjoin.powerBasis_dim, adjoin.powerBasis_gen, hmin, minpoly_of_int_root hirr h,
    natDegree_mul_C (inv_ne_zero hl), natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),
    coeff_mul_C, coeff_map, div_eq_mul_inv]
  rfl

/-- Every branch has zero normalized valuation at primes larger than both outer coefficients. -/
theorem logVal_root {z : algLogs} {f : ℤ[X]} (hirr : Irreducible f)
    (h : aeval (Complex.exp z) f = 0) (p : ℕ) [Fact p.Prime]
    (h₁ : f.leadingCoeff.natAbs < p) (h₀ : (f.coeff 0).natAbs < p) :
    logVal p z = 0 := by
  have hx := (mem_algLogs.mp z.property).isIntegral
  have hl : (f.leadingCoeff : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  have hc : (f.coeff 0 : ℚ) ≠ 0 := by
    have hn := minpoly.coeff_zero_ne_zero hx (Complex.exp_ne_zero z)
    rw [minpoly_of_int_root hirr h, coeff_mul_C, coeff_map] at hn
    exact left_ne_zero_of_mul hn
  rw [logVal_apply, normVal, norm_of_int_root hirr h, padicValRat.mul (by simp) (div_ne_zero hc hl),
    padicValRat.pow, padicValRat.neg, padicValRat.one, padicValRat.div hc hl,
    padicValRat.of_int, padicValRat.of_int, padicValInt, padicValInt,
    padicValNat_of_lt p h₀, padicValNat_of_lt p h₁]
  simp

end TailProof

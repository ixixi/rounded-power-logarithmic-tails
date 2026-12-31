module

public import TailProof.Products.Floor

/-! The normalized rational valuation of the norm of a nonzero algebraic number. -/

@[expose] public noncomputable section

namespace TailProof

open Module IntermediateField

/-- Use the simple field to fix a value before choosing any common number field. -/
def normVal (p : ℕ) (x : ℂ) : ℚ :=
  (padicValRat p (Algebra.norm ℚ (AdjoinSimple.gen ℚ x)) : ℚ) / finrank ℚ ℚ⟮x⟯

variable (p : ℕ) [Fact p.Prime]

/-- The extension degree cancels, so every containing number field gives the same value. -/
theorem normVal_eq (D : IntermediateField ℚ ℂ) [FiniteDimensional ℚ D] (x : D) :
    normVal p x = (padicValRat p (Algebra.norm ℚ x) : ℚ) / finrank ℚ D := by
  let F := ℚ⟮(x : ℂ)⟯
  have h : F ≤ D := adjoin_simple_le_iff.mpr x.property
  let := (inclusion h).toAlgebra
  have : FiniteDimensional ℚ F := adjoin.finiteDimensional
    (IntermediateField.isIntegral_iff.mp <| Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional F D := FiniteDimensional.right ℚ F D
  let u : F := AdjoinSimple.gen ℚ (x : ℂ)
  have hu : Algebra.norm ℚ x = Algebra.norm ℚ u ^ finrank F D := by
    have hx : x = algebraMap F D u := rfl
    rw [hx, ← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow]
  have hn : (finrank F D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  change (padicValRat p (Algebra.norm ℚ u) : ℚ) / finrank ℚ F = _
  have degree (K L : Type) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] :
      finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  rw [hu, padicValRat.pow, ← degree F D, Nat.cast_mul, Int.cast_mul,
    Int.cast_natCast, mul_comm (finrank ℚ F : ℚ), mul_div_mul_left _ _ hn]

theorem normVal_mul {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    normVal p (x * y) = normVal p x + normVal p y := by
  have := adjoin.finiteDimensional hx.isIntegral
  have := adjoin.finiteDimensional hy.isIntegral
  let D := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let u : D := ⟨x, (show ℚ⟮x⟯ ≤ D from le_sup_left) (mem_adjoin_simple_self ℚ x)⟩
  let v : D := ⟨y, (show ℚ⟮y⟯ ≤ D from le_sup_right) (mem_adjoin_simple_self ℚ y)⟩
  have hu : u ≠ 0 := fun e => hx₀ (congrArg Subtype.val e)
  have hv : v ≠ 0 := fun e => hy₀ (congrArg Subtype.val e)
  change normVal p ((u * v : D) : ℂ) = normVal p u + normVal p v
  rw [normVal_eq p D, normVal_eq p D, normVal_eq p D, map_mul,
    padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hu) (Algebra.norm_ne_zero_iff.mpr hv),
    Int.cast_add, add_div]

theorem normVal_rat (q : ℚ) : normVal p (q : ℂ) = (padicValRat p q : ℚ) := by
  let D : IntermediateField ℚ ℂ := ⊥
  have h : ((algebraMap ℚ D q : D) : ℂ) = (q : ℂ) := by simp
  have hn : (finrank ℚ D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [← h, normVal_eq p D, Algebra.norm_algebraMap, padicValRat.pow, Int.cast_mul,
    Int.cast_natCast, mul_comm, mul_div_cancel_right₀ _ hn]

theorem normVal_unit {x : ℂ} (hu : IsIntegral ℤ x) (hi : IsIntegral ℤ x⁻¹) :
    normVal p x = 0 := by
  let u := AdjoinSimple.gen ℚ x
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hu.tower_top
  have h : IsIntegral ℤ u := coe_isIntegral_iff.mp hu
  have h' : IsIntegral ℤ u⁻¹ := coe_isIntegral_iff.mp hi
  have nonneg (q : ℚ) (hq : IsIntegral ℤ q) : 0 ≤ padicValRat p q := by
    obtain ⟨n, hn⟩ := hq.mem_range_ratCast_iff.mp ⟨q, by simp⟩
    rw [← hn, padicValRat.of_int]
    exact Int.natCast_nonneg _
  have hl := nonneg _ (Algebra.isIntegral_norm ℚ h)
  have hr := nonneg _ (Algebra.isIntegral_norm ℚ h')
  rw [Algebra.norm_inv, padicValRat.inv] at hr
  have hv : padicValRat p (Algebra.norm ℚ u) = 0 := by omega
  change (padicValRat p (Algebra.norm ℚ u) : ℚ) / finrank ℚ ℚ⟮x⟯ = 0
  rw [hv, Int.cast_zero, zero_div]

omit [Fact p.Prime] in
theorem padicValNat_of_lt {n : ℕ} (h : n < p) : padicValNat p n = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  exact padicValNat.eq_zero_of_not_dvd fun h' => h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h')

omit [Fact p.Prime] in
theorem normVal_finite (x : ℂ) : {q : ℕ | normVal q x ≠ 0}.Finite := by
  let a := Algebra.norm ℚ (AdjoinSimple.gen ℚ x)
  apply (Set.finite_Iic (max a.num.natAbs a.den)).subset
  intro q hq
  by_contra h
  have hq' : max a.num.natAbs a.den < q := lt_of_not_ge h
  apply hq
  change (padicValRat q a : ℚ) / finrank ℚ ℚ⟮x⟯ = 0
  rw [padicValRat_def, padicValInt, padicValNat_of_lt q (lt_of_le_of_lt (le_max_left _ _) hq'),
    padicValNat_of_lt q (lt_of_le_of_lt (le_max_right _ _) hq')]
  simp

end TailProof

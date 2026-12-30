module

public import TailProof.Products.FunctionOrbit

/-! Rank deficiency of bounded monomials at a dependent point.
Rectangular boxes keep the dimension count elementary. -/

@[expose] public noncomputable section

namespace TailProof.Products

open MvPolynomial Module Filter
open scoped Classical

variable {ι : Type} [Fintype ι]

def boxExp {D : ℕ} (e : ι → Fin (D + 1)) (j : ι) : ℕ := (e j).val

omit [Fintype ι] in
theorem boxExp_inj (D : ℕ) : Function.Injective (boxExp (ι := ι) (D := D)) :=
  fun _ _ h => funext (fun i => Fin.ext (congrFun h i))

def boxEquiv (ι : Type) [Fintype ι] (D : ℕ) :
    {s : ι →₀ ℕ // ∀ i, s i ≤ D} ≃ (ι → Fin (D + 1)) where
  toFun s i := ⟨s.val i, Nat.lt_succ_of_le (s.property i)⟩
  invFun e := ⟨Finsupp.equivFunOnFinite.symm (boxExp e), by
    intro i
    simpa [boxExp] using Nat.le_of_lt_succ (e i).isLt⟩
  left_inv s := by ext i; simp [boxExp]
  right_inv e := by ext i; simp [boxExp]

theorem box_dim (ι : Type) [Fintype ι] (D : ℕ) :
    finrank ℚ (restrictDegree ι ℚ D) = (D+1) ^ Fintype.card ι := by
  classical
  let b := (basisRestrictSupport ℚ {s : ι →₀ ℕ | ∀ i, s i ≤ D}).reindex (boxEquiv ι D)
  exact (finrank_eq_card_basis b).trans (by simp)

theorem large_box (h s : ℕ) :
    ∃ r : ℕ, 3 * (r + h + 1) ^ s < 4 * (r + 1) ^ s := by
  have ht := ((tendsto_natCast_div_add_atTop (h : ℝ)).comp (tendsto_add_atTop_nat 1)).pow s
  rw [one_pow] at ht
  obtain ⟨r, hr⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1))).exists
  change (3 : ℝ) / 4 < (((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) + h)) ^ s at hr
  rw [div_pow, div_lt_div_iff₀ (by norm_num) (by positivity), mul_comm _ (4 : ℝ)] at hr
  push_cast at hr
  refine ⟨r, ?_⟩
  rw [add_right_comm r h 1]
  exact_mod_cast hr

def boxEval (v : ι → ℝ) (D : ℕ) : restrictDegree ι ℚ D →ₗ[ℚ] ℝ :=
  (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℝ).toLinearMap.comp (restrictDegree ι ℚ D).subtype

theorem boxEval_mono (v : ι → ℝ) (D : ℕ) (e : ι → Fin (D+1)) :
    mono v (boxExp e) ∈ LinearMap.range (boxEval v D) := by
  let t := (boxEquiv ι D).symm e
  have hm : monomial t.val (1 : ℚ) ∈ restrictDegree ι ℚ D :=
    (monomial_mem_restrictSupport ℚ).mpr (Or.inl t.property)
  refine ⟨⟨_, hm⟩, ?_⟩
  change (aeval v) (monomial t.val (1 : ℚ)) = _
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype]
  · simp [t, boxEquiv, mono]
  · simp

theorem box_kernel (v : ι → ℝ) (p : MvPolynomial ι ℚ) (h0 : p ≠ 0)
    (hp : aeval v p = 0) (r : ℕ) :
    (r+1) ^ Fintype.card ι ≤ finrank ℚ (LinearMap.ker (boxEval v (r+p.totalDegree))) := by
  classical
  let D := r + p.totalDegree
  have hmul (q : restrictDegree ι ℚ r) : q.val * p ∈ restrictDegree ι ℚ D := by
    apply (mem_restrictDegree_iff_sup ι _ D).mpr
    intro i
    have hq := (mem_restrictDegree_iff_sup ι q.val r).mp q.property i
    exact (degreeOf_mul_le i q.val p).trans (Nat.add_le_add hq (degreeOf_le_totalDegree p i))
  have hker (q : restrictDegree ι ℚ r) :
      (⟨_, hmul q⟩ : restrictDegree ι ℚ D) ∈ LinearMap.ker (boxEval v D) := by
    change aeval v (q.val * p) = 0
    rw [map_mul, hp, mul_zero]
  let L : restrictDegree ι ℚ r →ₗ[ℚ] LinearMap.ker (boxEval v D) :=
    { toFun := fun q => ⟨_, hker q⟩
      map_add' := by intro x y; apply Subtype.ext; apply Subtype.ext; exact add_mul _ _ _
      map_smul' := by intro a x; apply Subtype.ext; apply Subtype.ext; exact smul_mul_assoc _ _ _ }
  have hL : Function.Injective L := by
    intro x y h
    exact Subtype.ext (mul_right_cancel₀ h0 (congrArg (fun t => t.val.val) h))
  rw [← box_dim ι r]
  exact LinearMap.finrank_le_finrank_of_injective hL

theorem rank_deficiency {v : ι → ℝ} (h : ¬AlgebraicIndependent ℚ v) :
    ∃ (D : ℕ) (V : Submodule ℚ ℝ), Module.Finite ℚ V ∧
      (∀ e : ι → Fin (D+1), mono v (boxExp e) ∈ V) ∧
      4 * finrank ℚ V < Fintype.card (ι → Fin (D+1)) := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p, hp, hp0⟩ := h
  obtain ⟨r, hr⟩ := large_box p.totalDegree (Fintype.card ι)
  let D := r + p.totalDegree
  refine ⟨D, LinearMap.range (boxEval v D), inferInstance, boxEval_mono _ _, ?_⟩
  have hk := box_kernel v p hp0 hp r
  have he := (boxEval v D).finrank_range_add_finrank_ker
  rw [box_dim] at he
  rw [Fintype.card_fun, Fintype.card_fin]
  unfold D at *
  omega

end TailProof.Products

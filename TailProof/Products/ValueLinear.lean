module

public import TailProof.Products.ValueDimension

/-! Constructing the integer coefficients of the auxiliary expression. -/

@[expose] public noncomputable section

namespace TailProof.Products

open Polynomial Module

variable {β : Type} [Fintype β]

theorem integer_relation (V : Submodule ℚ ℝ) [Module.Finite ℚ V] {l : ℕ}
    (hl : 0 < l) (hdim : 4 * finrank ℚ V < Fintype.card β)
    (w : β × Fin l → Fin (4*l) → V) :
    ∃ c : β × Fin l → ℤ, (∃ i, c i ≠ 0) ∧ ∑ i, c i • w i = 0 := by
  have h : ¬ LinearIndependent ℚ w := by
    intro hw
    have hle := hw.fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_fin, Module.finrank_pi_fintype] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have ht := Nat.mul_lt_mul_of_pos_right hdim hl
    rw [mul_right_comm 4] at ht
    exact (not_le.mpr ht) hle
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.not_linearIndependent_iff] at h
  obtain ⟨c, hc, hc'⟩ := h
  exact ⟨c, hc', hc⟩

def interpolation {l : ℕ} (v : β → ℝ) (P : β × Fin l → ℚ[X]) (c : β × Fin l → ℤ) : ℝ[X] :=
  ∑ i, C ((c i : ℝ) * v i.1) * (P i).map (algebraMap ℚ ℝ)

theorem integer_interpolation (V : Submodule ℚ ℝ) [Module.Finite ℚ V]
    {l : ℕ} (hl : 0 < l) (hdim : 4 * finrank ℚ V < Fintype.card β)
    (v : β → ℝ) (hv : ∀ i, v i ∈ V) (P : β × Fin l → ℚ[X]) :
    ∃ c : β × Fin l → ℤ, (∃ i, c i ≠ 0) ∧ Polynomial.X ^ (4*l) ∣ interpolation v P c := by
  let w : β × Fin l → Fin (4*l) → V :=
    fun i j => (P i).coeff j.val • (⟨v i.1, hv i.1⟩ : V)
  obtain ⟨c, hc, hw⟩ := integer_relation V hl hdim w
  refine ⟨c, hc, X_pow_dvd_iff.mpr ?_⟩
  intro j hj
  have he := congrArg (fun t : Fin (4*l) → V => (t ⟨j,hj⟩).val) hw
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, w, Submodule.coe_zero, zsmul_eq_mul,
    Rat.smul_def] at he
  simp only [interpolation, finsetSum_coeff, coeff_C_mul, coeff_map, eq_ratCast]
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end TailProof.Products

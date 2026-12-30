module

public import TailProof.Products.OrbitCut
public import TailProof.Products.OrbitFormula
public import OrbitProof.Orbit.Field
public import TailProof.Arithmetic.Diff

/-! Perturbation-field witnesses with two variables and one polynomial. -/

public section

namespace TailProof

open Filter OrbitProof NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace Orbit

variable {F : IntermediateField ℚ ℂ} [NumberField F]

theorem initial_cost (x : F) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    absLogHeight₁ ((initial x m j : F) : ℂ) ≤ cost x * (m * (5 : ℝ) ^ j) := by
  rw [absLogHeight_coe, initial]
  refine (height_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range j, cost x * ((m * 5 ^ i : ℕ) : ℝ) :=
      Finset.sum_le_sum (fun i _ => poly_cost x (by positivity))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_indices m j) (cost_pos x).le

theorem admissible_unit {x : F} (hx : (x : ℂ) = α) {m : ℕ} {σ : ℝ} {j : ℕ → ℕ}
    (hj : ∀ᶠ N : ℕ in atTop, m * (5 : ℝ) ^ j N ≤ 5 * (σ * N)) :
    IsAux 1 (fun N => N) (fun N => ((x ^ (m * 5 ^ j N) : F) : ℂ)) := by
  refine Or.inl ⟨5 * σ * height x, ?_⟩
  filter_upwards [hj] with N hN
  constructor
  · change IsAuxUnit 1 (F.val (x ^ _))
    rw [map_pow]
    exact aux_unit hx _
  · rw [absLogHeight_coe, height_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hN (height_nonneg x)]

omit [NumberField F] in
theorem formula_error {x : F} (hx : (x : ℂ) = α) {m : ℕ} (hm : 0 < m)
    (j t : ℕ) {δ : ℝ} (he : α ^ (m * 5 ^ (j+t)) ≤ δ) :
    (formula F t).Approx (fun _ => initial x m j)
      (fun _ => x ^ (m * 5 ^ j)) (fun _ => (M m : ℂ)) δ := by
  constructor
  · simp [formula]
  rintro ⟨⟩
  dsimp only
  rw [formula_eval, initial_coe hx hm]
  simpa only [formula, map_one, IntermediateField.coe_one, div_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    (product_error hm (j+t)).trans he

theorem approximate {x : F} (hx : (x : ℂ) = α) {m : ℕ} (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    Approximates F 1 Unit 1 (5 * cost x) σ A (fun _ : Unit => (M m : ℂ)) := by
  obtain ⟨j, hj⟩ := scales hm hσ
  obtain ⟨t, ht⟩ := padding hσ A
  obtain ⟨U, hU⟩ := formula_bound F t
  refine ⟨Unit, Unit, inferInstance, inferInstance, U, fun _ => formula F t,
    fun _ => (), fun N _ => initial x m (j N), fun N _ => x ^ (m * 5 ^ j N),
    fun _ => hU, fun _ => admissible_unit hx (hj.mono fun _ h => h.2), ?_⟩
  filter_upwards [hj] with N hN
  refine ⟨fun _ => (initial_cost x hm (j N)).trans ?_,
    formula_error hx hm _ _ (ht N m (j N) hN.1)⟩
  linarith [mul_le_mul_of_nonneg_left hN.2 (cost_pos x).le]

end Orbit

theorem productOrbit {m : ℕ} (hm : 0 < m) : IsOrbit (M m : ℂ) := by
  obtain ⟨F, hF, hG, x, hx⟩ := Orbit.fixed_field
  exact ⟨F, hF, hG, 1, by decide, Unit, inferInstance, 1, 5 * Orbit.cost x,
    mul_pos (by norm_num) (Orbit.cost_pos x),
    fun _ hσ _ A _ => Orbit.approximate hx hm hσ A⟩

theorem product_mem_field {m : ℕ} (hm : 0 < m) : (M m : ℂ) ∈ orbitField :=
  mem_orbitField.mpr (productOrbit hm)

theorem K0_le_orbitField : K0 ≤ orbitField := products_le (fun _ hm => product_mem_field hm)

theorem disjoint_products {Ω : IntermediateField k ℂ} (h : Ω.LinearDisjoint orbitField) :
    Ω.LinearDisjoint K0 := h.of_le_right K0_le_orbitField

end TailProof

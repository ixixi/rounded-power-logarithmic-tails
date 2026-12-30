module

public import TailProof.Products.Floor

/-! A sharp tail bound and one transition scale for every precision. -/

@[expose] public noncomputable section

namespace TailProof

open Filter

theorem prod_lower {m : ℕ} (hm : 0 < m) (n : ℕ) :
    1 - α ^ m ≤ ∏ j ∈ Finset.range n, a (m * 5 ^ j) := by
  induction n generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    linarith [pow_pos alpha_pos m]
  | succ n ih =>
    rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
    have he : ∀ j : ℕ, m * 5 ^ (j+1) = m * 5 * 5 ^ j := by
      intro j
      rw [pow_succ', mul_assoc]
    simp_rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by positivity)) (a_pos hm).le)
    have h : α ^ (m * 5) ≤ (α ^ m) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one alpha_pos.le alpha_lt_one.le (by omega)
    have h' := mul_le_of_le_one_left (pow_pos alpha_pos (m * 5)).le (a_lt_one hm).le
    have ha := a_eq hm
    linarith

theorem M_lower {m : ℕ} (hm : 0 < m) : 1 - α ^ m ≤ M m :=
  ge_of_tendsto (M_hasProd hm).tendsto_prod_nat (.of_forall (prod_lower hm))

theorem M_le_one {m : ℕ} (hm : 0 < m) : M m ≤ 1 :=
  le_of_tendsto (M_hasProd hm).tendsto_prod_nat (.of_forall fun _ =>
    Finset.prod_le_one₀ (fun _ _ => (a_pos (by positivity)).le)
      (fun _ _ => (a_lt_one (by positivity)).le))

theorem product_error {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(∏ j ∈ Finset.range n, a (m * 5 ^ j)) - M m| ≤ α ^ (m * 5 ^ n) := by
  let u := ∏ j ∈ Finset.range n, a (m * 5 ^ j)
  have hu : u ≤ 1 := Finset.prod_le_one₀ (fun _ _ => (a_pos (by positivity)).le)
    (fun _ _ => (a_lt_one (by positivity)).le)
  have hu' : 0 < u := Finset.prod_pos fun _ _ => a_pos (by positivity)
  have hn : 0 < m * 5 ^ n := by positivity
  have hv := sub_nonneg.mpr (M_le_one hn)
  rw [tail hm n]
  change |u - u * M (m * 5 ^ n)| ≤ _
  have hd : u - u * M (m * 5 ^ n) = u * (1 - M (m * 5 ^ n)) := by ring
  rw [hd, abs_of_nonneg (mul_nonneg hu'.le hv)]
  exact (mul_le_of_le_one_left hv hu).trans (by linarith [M_lower hn])

namespace Orbit

/-- At large scales the boundary lies between two consecutive positive powers. -/
theorem scale_exists {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : m ≤ x) :
    ∃ j : ℕ, x ≤ m * (5 : ℝ) ^ j ∧ m * (5 : ℝ) ^ j ≤ 5 * x := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h : ∃ j : ℕ, x ≤ m * (5 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x / m) (by norm_num : (1 : ℝ) < 5)
    exact ⟨j, ((div_lt_iff₀' hm').mp hj).le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases hj : Nat.find h with
  | zero =>
    rw [pow_zero, mul_one]
    linarith
  | succ j =>
    have hi : m * (5 : ℝ) ^ j < x := lt_of_not_ge (Nat.find_min h (by omega))
    rw [pow_succ]
    linarith

theorem scales {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) :
    ∃ cut : ℕ → ℕ, ∀ᶠ N : ℕ in atTop,
      σ * N ≤ m * (5 : ℝ) ^ cut N ∧ m * (5 : ℝ) ^ cut N ≤ 5 * (σ * N) := by
  choose cut hcut using fun (N : ℕ) => scale_exists hm (le_max_left (m : ℝ) (σ * N))
  refine ⟨cut, ?_⟩
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (m / σ)))] with N hN
  simpa only [max_eq_right ((div_le_iff₀' hσ).mp hN)] using hcut N

theorem padding {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    ∃ t : ℕ, ∀ (N m j : ℕ), σ * N ≤ m * (5 : ℝ) ^ j →
      α ^ (m * 5 ^ (j + t)) ≤ Real.exp (-A * N) := by
  have h : 0 < -Real.log α := neg_pos.mpr (Real.log_neg alpha_pos alpha_lt_one)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (A / (σ * -Real.log α))
    (by norm_num : (1 : ℝ) < 5)
  have ht' := (div_lt_iff₀ (mul_pos hσ h)).mp ht
  refine ⟨t, fun N m j hj => ?_⟩
  rw [← Real.exp_log (pow_pos alpha_pos _), Real.log_pow, Real.exp_le_exp]
  push_cast
  rw [pow_add]
  have h₁ := mul_le_mul_of_nonneg_right hj (mul_pos (by positivity : 0 < (5 : ℝ) ^ t) h).le
  have h₂ := mul_le_mul_of_nonneg_right ht'.le (Nat.cast_nonneg (α := ℝ) N)
  linarith

theorem sum_indices (m j : ℕ) :
    ∑ i ∈ Finset.range j, ((m * 5 ^ i : ℕ) : ℝ) ≤ m * (5 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    linarith [show 0 ≤ (m : ℝ) * 5 ^ j by positivity]

end Orbit

end TailProof

module

public import TailProof.Products.FunctionRoots
public import TailProof.Products.Floor

/-! Independence over complex polynomials along the fifth-power orbit. -/

@[expose] public noncomputable section

namespace TailProof.Products

open Polynomial Filter

def point (n : ℕ) : ℝ := α ^ (5 ^ n : ℕ)

theorem point_pos (n : ℕ) : 0 < point n := pow_pos alpha_pos _

theorem point_lt_one (n : ℕ) : point n < 1 :=
  pow_lt_one₀ alpha_pos.le alpha_lt_one (by positivity)

theorem point_step (n : ℕ) : point (n + 1) = point n ^ 5 := by
  rw [point, point, pow_succ, pow_mul]

theorem point_tendsto : Tendsto point atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one alpha_pos.le alpha_lt_one).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (5 : ℕ)))

theorem point_inj : Function.Injective (fun n => (point n : ℂ)) := by
  have h : StrictAnti point := (pow_right_strictAnti₀ alpha_pos alpha_lt_one).comp_strictMono
    (pow_right_strictMono₀ (by decide : 1 < (5 : ℕ)))
  exact Complex.ofReal_injective.comp h.injective

def prefixProd (d : J) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, a (d.val * 5 ^ j)

theorem prefixProd_pos (d : J) (n : ℕ) : 0 < prefixProd d n := by
  have hd := d.property.1
  exact Finset.prod_pos fun _ _ => a_pos (by positivity)

theorem prefixProd_le_one (d : J) (n : ℕ) : prefixProd d n ≤ 1 := by
  have hd := d.property.1
  exact Finset.prod_le_one₀ (fun _ _ => (a_pos (by positivity)).le)
    (fun _ _ => (a_lt_one (by positivity)).le)

theorem factorPoly_point (d : J) (n : ℕ) :
    (factorPoly d).eval (point n : ℂ) = a (d.val * 5 ^ n) := by
  have hd := d.property.1
  rw [eval_factorPoly, a_eq (by positivity), point, mul_comm, pow_mul]
  push_cast
  rfl

variable {ι β : Type*} [Fintype ι] {d : ι → J} {e : β → ι → ℕ}

/-- Eliminate one monomial after a single shift. The common multiplier
allows the same proof for both the product functions and their reciprocals. -/
theorem orbit_independent (hd : Function.Injective d) (he : Function.Injective e)
    (u : β → ℕ → ℂ) (hu : ∀ i n, u i n ≠ 0)
    (q : ℕ → ℂ)
    (hs : ∀ i n, u i (n + 1) * q n = u i n * (stepPoly d (e i)).eval (point n : ℂ))
    (s : Finset β) (f : β → ℂ[X])
    (hf : ∀ᶠ n in atTop, ∑ i ∈ s, (f i).eval (point n : ℂ) * u i n = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.eraseInduction generalizing f with
  | _ s ih =>
    intro i hi
    by_contra hfi
    let g : β → ℂ[X] := fun j => expand ℂ 5 (f j) * stepPoly d (e j)
    have hg : ∀ᶠ n in atTop, ∑ j ∈ s, (g j).eval (point n : ℂ) * u j n = 0 := by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hf] with n hn
      rw [← mul_zero (q n), ← hn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, eval_mul, expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X,
        point_step, Complex.ofReal_pow]
      linear_combination - (f j).eval ((point n : ℂ) ^ 5) * hs j n
    let r : β → ℂ[X] := fun j => g j * f i - g i * f j
    have hr : ∀ᶠ n in atTop, ∑ j ∈ s.erase i, (r j).eval (point n : ℂ) * u j n = 0 := by
      filter_upwards [hf, hg] with n hn hn'
      have hri : r i = 0 := sub_self _
      have hsum := s.sum_erase_add (fun j => (r j).eval (point n : ℂ) * u j n) hi
      rw [hri, eval_zero, zero_mul, add_zero] at hsum
      rw [hsum]
      calc
        _ = (f i).eval (point n : ℂ) * (∑ j ∈ s, (g j).eval (point n : ℂ) * u j n) -
            (g i).eval (point n : ℂ) * (∑ j ∈ s, (f j).eval (point n : ℂ) * u j n) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [r, eval_sub, eval_mul]
          ring
        _ = 0 := by rw [hn, hn']; ring
    have hrest (j : β) (hj : j ∈ s) (hne : j ≠ i) : f j = 0 := by
      by_contra hfj
      have hrj := ih i hi r hr j (Finset.mem_erase.mpr ⟨hne, hj⟩)
      exact hne (he (step_rigidity d hd (e j) (e i) hfj hfi (sub_eq_zero.mp hrj)))
    have ht := point_inj.tendsto_cofinite.mono_left atTop_le_cofinite
    obtain ⟨n, hn, hn'⟩ := (hf.and (ht.eventually (eventually_eval_ne_zero_cofinite hfi))).exists
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hne => by
      rw [hrest j hj hne, eval_zero, zero_mul])] at hn
    exact mul_ne_zero hn' (hu i n) hn

def mono {R : Type*} [CommMonoid R] (v : ι → R) (x : ι → ℕ) : R :=
  ∏ i, v i ^ x i

theorem prefix_independent (hd : Function.Injective d) (he : Function.Injective e)
    (s : Finset β) (f : β → ℂ[X])
    (hf : ∀ᶠ n in atTop, ∑ i ∈ s, (f i).eval (point n : ℂ) *
      ((mono (fun j => prefixProd (d j) n) (e i) : ℝ) : ℂ) = 0) : ∀ i ∈ s, f i = 0 := by
  refine orbit_independent hd he (fun i n => ↑(mono (fun j => prefixProd (d j) n) (e i) : ℝ))
    ?_ (fun _ => 1) ?_ s f hf
  · intro i n
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun _ _ =>
      pow_pos (prefixProd_pos _ _) _).ne'
  · intro i n
    simp only [mono, stepPoly, eval_prod, eval_pow, factorPoly_point, prefixProd,
      Finset.prod_range_succ, mul_pow, Finset.prod_mul_distrib, mul_one,
      Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]

end TailProof.Products

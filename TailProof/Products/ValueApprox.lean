module

public import TailProof.Products.Norm
public import TailProof.Products.OrbitCut

/-! Finite shifts of the orbit approximate each fixed monomial to any
prescribed order, using the elementary tail bound. -/

@[expose] public noncomputable section

namespace TailProof.Products

open Filter Polynomial

def Approximates (m : ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto f atTop (nhds a) ∧
  Tendsto (fun n => (f n - a) / point n ^ m) atTop (nhds 0)

theorem Approximates.mul {m : ℕ} {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Approximates m f a) (hg : Approximates m g b) :
    Approximates m (fun n => f n * g n) (a * b) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have h := (hf.2.mul hg.1).add (hg.2.mul_const a)
  rw [zero_mul, zero_mul, add_zero] at h
  refine h.congr fun n => ?_
  ring

theorem Approximates.pow {m : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (hf : Approximates m f a) (r : ℕ) :
    Approximates m (fun n => f n ^ r) (a ^ r) := by
  induction r with
  | zero => simp [Approximates]
  | succ r ih => simpa only [pow_succ] using ih.mul hf

theorem Approximates.prod {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i, Approximates m (f i) (a i)) :
    Approximates m (fun n => ∏ i ∈ s, f i n) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Approximates]
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem point_ratio {m r : ℕ} (hr : m < r) :
    Tendsto (fun n => point n ^ r / point n ^ m) atTop (nhds 0) := by
  have ht := point_tendsto.pow (r - m)
  rw [zero_pow (Nat.sub_pos_of_lt hr).ne'] at ht
  exact ht.congr (fun n => pow_sub₀ _ (point_pos n).ne' hr.le)

theorem prefix_approximates (d : J) {m r : ℕ} (hr : m < 5 ^ r) :
    Approximates m (fun n => prefixProd d (n+r)) (M d.val) := by
  have hd := d.property.1
  refine ⟨(M_hasProd hd).tendsto_prod_nat.comp (tendsto_add_atTop_nat r), ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (point_ratio hr)
  simp only [Function.comp_apply]
  rw [abs_div, abs_of_pos (pow_pos (point_pos n) _)]
  apply div_le_div_of_nonneg_right _ (pow_pos (point_pos n) m).le
  apply (product_error hd (n+r)).trans
  rw [point, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one alpha_pos.le alpha_lt_one.le (Nat.le_mul_of_pos_left _ hd)

variable {ι : Type} [Fintype ι]

def target (d : ι → J) (e : ι → ℕ) : ℝ := mono (fun i => M (d i).val) e

theorem mono_approximates (d : ι → J) (e : ι → ℕ) {m r : ℕ} (hr : m < 5 ^ r) :
    Approximates m (fun n => prefixMono d e (n+r)) (target d e) :=
  Approximates.prod Finset.univ (fun i => (prefix_approximates (d i) hr).pow (e i))

def shiftPoly (d : ι → J) (e : ι → ℕ) (r : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range r, ∏ i, (1 - Polynomial.X ^ ((d i).val * 5 ^ j) +
    (Polynomial.X ^ ((d i).val * 5 ^ j)) ^ 2) ^ e i

theorem shiftPoly_zero (d : ι → J) (e : ι → ℕ) (r : ℕ) :
    (shiftPoly d e r).eval 0 = 1 := by
  unfold shiftPoly
  rw [eval_prod]
  apply Finset.prod_eq_one
  intro j _
  rw [eval_prod]
  apply Finset.prod_eq_one
  intro i _
  have h : (d i).val * 5 ^ j ≠ 0 := Nat.mul_ne_zero (d i).property.1.ne' (by positivity)
  simp [h]

theorem shiftPoly_point (d : ι → J) (e : ι → ℕ) (r n : ℕ) :
    prefixMono d e n * aeval (point n) (shiftPoly d e r) = prefixMono d e (n+r) := by
  have hs (j : ℕ) (i : ι) :
      1 - point n ^ ((d i).val * 5 ^ j) + (point n ^ ((d i).val * 5 ^ j)) ^ 2 =
        a ((d i).val * 5 ^ (n+j)) := by
    have hi := (d i).property.1
    rw [a_eq (by positivity), point, ← pow_mul, pow_add, mul_left_comm]
  simp only [shiftPoly, map_prod, map_pow, map_add, map_sub, map_one,
    aeval_X, hs, prefixMono, mono, prefixProd, Finset.prod_range_add, mul_pow,
    Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.range r)]
  simp [Finset.prod_pow]

end TailProof.Products

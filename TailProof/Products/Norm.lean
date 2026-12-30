module

public import TailProof.Products.FunctionOrbit

/-! An elementary certificate for the two embeddings of ℤ[α]. Only
the actual finite products occur in the argument. -/

@[expose] public noncomputable section

namespace TailProof.Products

def Paired (x y : ℝ) : Prop :=
  ∃ u v : ℤ, x = u + v * α ∧ y = u + v * γ

namespace Paired

variable {x y x' y' : ℝ}

theorem int (a : ℤ) : Paired a a := ⟨a, 0, by simp⟩

theorem generators : Paired α γ := ⟨0, 1, by simp⟩

theorem add (h : Paired x y) (h' : Paired x' y') : Paired (x + x') (y + y') := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  obtain ⟨u', v', rfl, rfl⟩ := h'
  exact ⟨u + u', v + v', by push_cast; constructor <;> ring⟩

theorem mul (h : Paired x y) (h' : Paired x' y') : Paired (x * x') (y * y') := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  obtain ⟨u', v', rfl, rfl⟩ := h'
  refine ⟨u*u' - v*v', u*v' + v*u' + 3*v*v', ?_⟩
  push_cast
  constructor
  · linear_combination (v:ℝ) * v' * alpha_quadratic
  · linear_combination (v:ℝ) * v' * gamma_quadratic

theorem pow (h : Paired x y) (m : ℕ) : Paired (x ^ m) (y ^ m) := by
  induction m with
  | zero => simpa using int 1
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ s, Paired (f i) (g i)) :
    Paired (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using int 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

theorem sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ s, Paired (f i) (g i)) :
    Paired (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using int 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

theorem norm_lower (h : Paired x y) (hx : x ≠ 0) : 1 ≤ |x * y| := by
  obtain ⟨u, v, h1, h2⟩ := h
  have hg : Irrational γ := by
    rw [gamma_eq_golden_sq, Real.goldenRatio_sq]
    simpa using Real.goldenRatio_irrational.add_intCast 1
  have hy : y ≠ 0 := by
    by_cases hv : v = 0
    · rwa [show y = x by rw [h1, h2, hv]; ring]
    rw [h2]
    exact ((hg.intCast_mul hv).intCast_add u).ne_zero
  let b := u ^ 2 + 3 * u * v + v ^ 2
  have hb : x * y = b := by
    rw [h1, h2]
    unfold b
    push_cast
    linear_combination (u:ℝ)*v*gamma_add_alpha + (v:ℝ)^2*gamma_mul_alpha
  have hb' : b ≠ 0 := by
    intro h0
    exact mul_ne_zero hx hy (by rw [hb, h0, Int.cast_zero])
  rw [hb]
  exact_mod_cast Int.one_le_abs hb'

end Paired

def conjugateCost (n : ℕ) := 2 * ∑ j ∈ Finset.range n, 5 ^ j

theorem conjugateCost_exact (n : ℕ) : 2 * conjugateCost n + 1 = 5 ^ n := by
  induction n with
  | zero => simp [conjugateCost]
  | succ n ih =>
    unfold conjugateCost at *
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem paired_factor (m : ℕ) : Paired (a m) (a m * γ ^ (2 * m)) := by
  have h := (Paired.int (B m)).mul (Paired.generators.pow m)
  have h1 : a m = B m * α ^ m := by rw [a, α, inv_pow, div_eq_mul_inv]
  have h2 : a m * γ ^ (2 * m) = B m * γ ^ m := by
    rw [a, two_mul, pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ gamma_pos.ne')]
  rw [h2, h1]
  exact h

theorem paired_prefix (d : J) (n : ℕ) :
    Paired (prefixProd d n) (prefixProd d n * γ ^ (d.val * conjugateCost n)) := by
  have h := Paired.prod (Finset.range n) (fun j => a (d.val * 5 ^ j))
    (fun j => a (d.val * 5 ^ j) * γ ^ (2 * (d.val * 5 ^ j))) (fun _ _ => paired_factor _)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_left_comm 2 d.val] at h
  exact h

variable {ι β : Type} [Fintype ι] [Fintype β]

def weight (d : ι → J) (e : ι → ℕ) : ℕ := ∑ i, (d i).val * e i

def prefixMono (d : ι → J) (e : ι → ℕ) (n : ℕ) : ℝ :=
  mono (fun i => prefixProd (d i) n) e

theorem prefixMono_pos (d : ι → J) (e : ι → ℕ) (n : ℕ) : 0 < prefixMono d e n :=
  Finset.prod_pos (fun _ _ => pow_pos (prefixProd_pos _ _) _)

theorem prefixMono_le_one (d : ι → J) (e : ι → ℕ) (n : ℕ) : prefixMono d e n ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (pow_pos (prefixProd_pos _ _) _).le)
    (fun _ _ => pow_le_one₀ (prefixProd_pos _ _).le (prefixProd_le_one _ _))

theorem paired_mono (d : ι → J) (e : ι → ℕ) (n : ℕ) :
    Paired (prefixMono d e n) (prefixMono d e n * γ ^ (weight d e * conjugateCost n)) := by
  have h := Paired.prod Finset.univ (fun i => prefixProd (d i) n ^ e i)
    (fun i => (prefixProd (d i) n * γ ^ ((d i).val * conjugateCost n)) ^ e i)
    (fun _ _ => (paired_prefix _ _).pow _)
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h
  have hs : (∑ i, (d i).val * conjugateCost n * e i) = weight d e * conjugateCost n := by
    rw [weight, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
  rw [hs] at h
  exact h

end TailProof.Products

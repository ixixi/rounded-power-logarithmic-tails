module

public import TailProof.Products.Floor
public import OrbitProof.Orbit.Polynomial
public import OrbitProof.Input.Height

/-! The same two variables suffice at every precision. -/

@[expose] public noncomputable section

namespace TailProof.Orbit

open OrbitProof MvPolynomial
open OAI.NumberTheory.Transcendence.Arith

/-- The first unconsumed exponent determines all the intermediate factors. -/
def formula (F : Type) [Field F] (t : ℕ) : Formula F Unit Unit Unit where
  den := 1
  num := fun _ => MvPolynomial.X (.inl ()) *
    ∏ i ∈ Finset.range t,
      (1 - MvPolynomial.X (.inr ()) ^ (5 ^ i : ℕ) +
        (MvPolynomial.X (.inr ()) ^ (5 ^ i : ℕ)) ^ 2)

theorem formula_bound (F : Type) [Field F] (t : ℕ) :
    ∃ U : ℕ, (formula F t).Bounded 1 U := by
  let x : MvPolynomial (Unit ⊕ Unit) F := MvPolynomial.X (.inr ())
  have hx (n : ℕ) : BiBound 0 n (x ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact BiBound.one
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul (BiBound.right ())
  have ha (n : ℕ) : BiBound 0 (n+n) (1 - x ^ n + (x ^ n)^2) := by
    rw [sub_eq_add_neg, sq]
    exact (BiBound.one.add ((hx n).neg.mono le_rfl (by omega))).add ((hx n).mul (hx n))
  have hp : ∃ U, BiBound 0 U
      (∏ i ∈ Finset.range t, (1 - x ^ (5^i : ℕ) + (x ^ (5^i : ℕ)) ^ 2)) := by
    induction t with
    | zero => exact ⟨0, by simp only [Finset.range_zero, Finset.prod_empty]; exact BiBound.one⟩
    | succ t ih =>
      obtain ⟨U, hU⟩ := ih
      rw [Finset.prod_range_succ]
      exact ⟨_, hU.mul (ha _)⟩
  obtain ⟨U, hU⟩ := hp
  exact ⟨0 + U, BiBound.one, fun _ => (BiBound.left ()).mul hU⟩

def poly {F : Type} [Field F] (z : F) := 1 - z + z ^ 2

def initial {F : Type} [Field F] (x : F) (m j : ℕ) :=
  ∏ i ∈ Finset.range j, poly (x ^ (m * 5 ^ i))

theorem formula_eval {F : Type} [Field F] (x : F) (m j t : ℕ) :
    eval (Sum.elim (fun _ => initial x m j) (fun _ => x ^ (m * 5 ^ j)))
      ((formula F t).num ()) = initial x m (j+t) := by
  simp only [formula, initial, map_mul, map_prod, map_add, map_sub, map_pow, map_one, eval_X,
    Sum.elim_inl, Sum.elim_inr, Finset.prod_range_add, pow_add, pow_mul, poly]

theorem initial_coe {F : IntermediateField ℚ ℂ} {x : F} (hx : (x : ℂ) = α)
    {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ((initial x m j : F) : ℂ) = ((∏ i ∈ Finset.range j, a (m * 5 ^ i) : ℝ) : ℂ) := by
  change F.val (initial x m j) = _
  rw [initial, map_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [poly, map_add, map_sub, map_one, map_pow, map_pow, a_eq (by positivity)]
  change 1 - (x : ℂ) ^ _ + ((x : ℂ) ^ _) ^ 2 = _
  rw [hx]
  push_cast
  rfl

theorem aux_unit {x : ℂ} (hx : x = α) (n : ℕ) : IsAuxUnit 1 (x ^ n) := by
  subst x
  refine ⟨pow_ne_zero _ (Complex.ofReal_ne_zero.mpr alpha_pos.ne'), 0, ?_, ?_⟩
  · rw [pow_zero, one_mul]
    exact alpha_integral.pow n
  · rw [pow_zero, one_mul, ← inv_pow, ← Complex.ofReal_inv, α, inv_inv]
    exact gamma_integral.pow n

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

def cost (x : F) := 2 * Real.log 2 + 3 * height x

omit [Algebra.IsAlgebraic ℚ F] in
theorem cost_pos (x : F) : 0 < cost x := by
  unfold cost
  linarith [height_nonneg x, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

theorem poly_cost (x : F) {m : ℕ} (hm : 0 < m) :
    height (poly (x ^ m)) ≤ cost x * m := by
  have h := height_add_le (1 - x ^ m) ((x ^ m) ^ 2)
  have hs := height_sub_le (1 : F) (x ^ m)
  rw [height_pow, height_pow] at h
  rw [height_one, height_pow] at hs
  have h' := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ m by exact_mod_cast hm)
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  unfold cost poly
  norm_num at h
  linarith



theorem fixed_field : ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (_ : IsGalois ℚ K) (x : K), (x : ℂ) = α := by
  let p := minpoly ℚ (α : ℂ)
  let K := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hi : IsIntegral ℚ (α : ℂ) := alpha_integral.tower_top
  have : p.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K p
  have : NumberField K := {}
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field
    (p := p) (minpoly.irreducible hi).separable
  have h : (α : ℂ) ∈ K := IntermediateField.subset_adjoin _ _ <|
    Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval _ _⟩
  exact ⟨K, inferInstance, inferInstance, ⟨_, h⟩, rfl⟩

end TailProof.Orbit

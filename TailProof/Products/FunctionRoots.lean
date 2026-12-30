module

public import TailProof.Products.Basic

/-! The polynomial obstruction for the fifth-power substitution. -/

@[expose] public noncomputable section

namespace TailProof.Products

open Polynomial
open scoped BigOperators

/-- Each primitive root has a fifth root of five times its order. -/
theorem fifth_preimage {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m) :
    ∃ w : ℂ, w ^ 5 = z ∧ IsPrimitiveRoot w (5 * m) := by
  have : NeZero m := ⟨hm.ne'⟩
  let w := Complex.exp (2 * Real.pi * Complex.I / ↑(5 * m : ℕ))
  have hw : IsPrimitiveRoot w (5 * m) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hw' : IsPrimitiveRoot (w ^ 5) m := hw.pow (by positivity) rfl
  obtain ⟨i, _, hi⟩ := hw'.eq_pow_of_pow_eq_one hz.pow_eq_one
  have hic : i.Coprime m := (hw'.pow_iff_coprime hm i).mp (hi.symm ▸ hz)
  have h5 : Nat.Prime 5 := by decide
  have aux : ∃ j : ℕ, j.Coprime m ∧ ¬ 5 ∣ j ∧ (w ^ 5) ^ j = z := by
    by_cases hi5 : 5 ∣ i
    · have hm5 : ¬ 5 ∣ m := h5.coprime_iff_not_dvd.mp (hic.of_dvd_left hi5)
      refine ⟨i + m, Nat.coprime_add_self_left.mpr hic, by omega, ?_⟩
      rw [pow_add, hw'.pow_eq_one, mul_one, hi]
    · exact ⟨i, hic, hi5, hi⟩
  obtain ⟨j, hj, hj5, he⟩ := aux
  refine ⟨w ^ j, by rw [← pow_mul, mul_comm, pow_mul, he], hw.pow_of_coprime _ ?_⟩
  exact (h5.coprime_iff_not_dvd.mpr hj5).symm.mul_right hj

def factorPoly (d : J) : ℂ[X] :=
  1 - Polynomial.X ^ d.val + (Polynomial.X ^ d.val) ^ 2

theorem eval_factorPoly (d : J) (z : ℂ) :
    (factorPoly d).eval z = 1 - z ^ d.val + (z ^ d.val) ^ 2 := by
  simp [factorPoly]

theorem factorPoly_zero (d : J) {z : ℂ} (hz : IsPrimitiveRoot z (6 * d.val)) :
    (factorPoly d).eval z = 0 := by
  have hd := d.property.1
  have hh : IsPrimitiveRoot (z ^ d.val) 6 := hz.pow (by positivity) (mul_comm _ _)
  have he := (Polynomial.IsRoot.def.mp (hh.isRoot_cyclotomic (by decide)))
  rw [cyclotomic_six] at he
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at he
  rw [eval_factorPoly]
  linear_combination he

theorem dvd_of_factorPoly_zero (d : J) {z : ℂ} {m : ℕ} (hz : IsPrimitiveRoot z m)
    (h : (factorPoly d).eval z = 0) : m ∣ 6 * d.val := by
  rw [eval_factorPoly] at h
  have he : IsRoot (cyclotomic 6 ℂ) (z ^ d.val) := by
    rw [Polynomial.IsRoot.def, cyclotomic_six]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    linear_combination h
  have h6 : IsPrimitiveRoot (z ^ d.val) 6 := isRoot_cyclotomic_iff.mp he
  apply hz.dvd_of_pow_eq_one
  rw [mul_comm, pow_mul, h6.pow_eq_one]

variable {ι : Type*} [Fintype ι] (d : ι → J)

def stepPoly (e : ι → ℕ) : ℂ[X] := ∏ i, factorPoly (d i) ^ e i

theorem stepPoly_ne_zero (e : ι → ℕ) : stepPoly d e ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply pow_ne_zero
  intro hp
  have he := eval_factorPoly (d i) 0
  simp [hp, (d i).property.1.ne'] at he

theorem eval_stepPoly_ne_zero (e : ι → ℕ) {z : ℂ} {m : ℕ}
    (hz : IsPrimitiveRoot z (5 * m)) : (stepPoly d e).eval z ≠ 0 := by
  rw [stepPoly, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_pow]
  apply pow_ne_zero
  intro hi
  have hp := (dvd_mul_right 5 m).trans (dvd_of_factorPoly_zero (d i) hz hi)
  exact (d i).property.2 (((show Nat.Prime 5 by decide).dvd_mul.mp hp).resolve_left (by decide))

/-- Pulling a zero back indefinitely contradicts finiteness of the roots.
Coprimality lets us avoid any argument about local multiplicities. -/
theorem no_primitive_zero (e f : ι → ℕ) {A B : ℂ[X]} (ha : A ≠ 0) (hab : IsCoprime A B)
    (he : expand ℂ 5 A * stepPoly d e * B = expand ℂ 5 B * stepPoly d f * A)
    {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m) : A.eval z ≠ 0 := by
  classical
  intro h
  have hz' : z ∈ A.roots.toFinset := by simpa [mem_roots ha, IsRoot.def] using h
  obtain ⟨y, hy, hmax⟩ := A.roots.toFinset.exists_max_image orderOf ⟨z, hz'⟩
  have hy' : A.eval y = 0 := by simpa [mem_roots ha, IsRoot.def] using hy
  have yo : 0 < orderOf y := lt_of_lt_of_le (hz.eq_orderOf ▸ hm) (hmax z hz')
  obtain ⟨w, hw, hwo⟩ := fifth_preimage yo (IsPrimitiveRoot.orderOf y)
  have hb : B.eval y ≠ 0 := ((hab.map (evalRingHom y)).ne_zero_or_ne_zero).resolve_left
    (not_not.mpr hy')
  have hh := congrArg (eval w) he
  simp only [expand_eq_comp_X_pow, eval_mul, eval_comp, eval_pow, eval_X, hw, hy', zero_mul]
    at hh
  have hw' : A.eval w = 0 := (mul_eq_zero.mp hh.symm).resolve_left
    (mul_ne_zero hb (eval_stepPoly_ne_zero d f hwo))
  have hw'' : w ∈ A.roots.toFinset := by simpa [mem_roots ha, IsRoot.def] using hw'
  have := hmax w hw''
  rw [← hwo.eq_orderOf] at this
  omega

theorem stepPoly_add (e f : ι → ℕ) :
    stepPoly d (e + f) = stepPoly d e * stepPoly d f := by
  simp [stepPoly, pow_add, Finset.prod_mul_distrib]

/-- At the largest remaining index the two multipliers differ, already
on the level of vanishing versus nonvanishing. -/
theorem separate_steps (hd : Function.Injective d) (e f : ι → ℕ) (hne : e ≠ f)
    (hdis : ∀ i, e i = 0 ∨ f i = 0) :
    ∃ (m : ℕ) (z : ℂ), 0 < m ∧ ¬ 5 ∣ m ∧ IsPrimitiveRoot z m ∧
      ¬ ((stepPoly d e).eval z = 0 ↔ (stepPoly d f).eval z = 0) := by
  classical
  let s := Finset.univ.filter (fun i => e i ≠ f i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => (d j).val) hs
  have hm : 0 < 6 * (d i).val := Nat.mul_pos (by decide) (d i).property.1
  have hm5 : ¬ 5 ∣ 6 * (d i).val := fun h =>
    (d i).property.2 (((show Nat.Prime 5 by decide).dvd_mul.mp h).resolve_left (by decide))
  let z := Complex.exp (2 * Real.pi * Complex.I / ↑(6 * (d i).val : ℕ))
  have hz : IsPrimitiveRoot z (6 * (d i).val) := Complex.isPrimitiveRoot_exp _ hm.ne'
  have heval (g : ι → ℕ) (hg : ∀ j, g j ≠ 0 → j ∈ s) :
      (stepPoly d g).eval z = 0 ↔ g i ≠ 0 := by
    simp only [stepPoly, eval_prod, eval_pow]
    constructor
    · intro h hi'
      apply Finset.prod_ne_zero_iff.mpr _ h
      intro j _
      by_cases hj : g j = 0
      · simp [hj]
      apply pow_ne_zero
      intro h0
      have h₁ := Nat.le_of_dvd (Nat.mul_pos (by decide) (d j).property.1)
        (dvd_of_factorPoly_zero (d j) hz h0)
      have h₂ : (d j).val ≤ (d i).val := hmax j (hg j hj)
      have hij : i = j := hd (Subtype.ext (by omega))
      exact hj (hij ▸ hi')
    · intro hi'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [factorPoly_zero _ hz, zero_pow hi'])
  refine ⟨_, z, hm, hm5, hz, ?_⟩
  rw [heval e (fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ((hdis j).resolve_left hj).symm ▸ hj⟩)]
  rw [heval f (fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun h => hj (h.symm.trans ((hdis j).resolve_right hj))⟩)]
  have h := (Finset.mem_filter.mp hi).2
  rcases hdis i with he | hf
  · rw [he] at h; simp [he, Ne.symm h]
  · simp [hf, hf ▸ h]

theorem step_rigidity (hd : Function.Injective d) (e f : ι → ℕ)
    {A B : ℂ[X]} (ha : A ≠ 0) (hb : B ≠ 0)
    (he : expand ℂ 5 A * stepPoly d e * B = expand ℂ 5 B * stepPoly d f * A) : e = f := by
  classical
  let G := GCDMonoid.gcd A B
  let U := A / G
  let V := B / G
  have hG : G ≠ 0 := gcd_ne_zero_of_right hb
  have hu : U ≠ 0 := left_div_gcd_ne_zero ha
  have hv : V ≠ 0 := right_div_gcd_ne_zero hb
  have huv : IsCoprime U V := isCoprime_div_gcd_div_gcd hb
  let q : ι → ℕ := fun i => min (e i) (f i)
  let a := e - q
  let b := f - q
  have he' : e = q + a := funext fun i => by simp [a, q]
  have hf' : f = q + b := funext fun i => by simp [b, q]
  have h' : expand ℂ 5 U * stepPoly d a * V = expand ℂ 5 V * stepPoly d b * U := by
    have hg' : expand ℂ 5 G ≠ 0 := fun h =>
      hG (expand_injective (by decide : 0 < 5) (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg' hG) (stepPoly_ne_zero d q))
    rw [he', hf', stepPoly_add, stepPoly_add,
      ← show G * U = A from EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left _ _),
      ← show G * V = B from EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right _ _),
      map_mul, map_mul] at he
    linear_combination he
  by_contra hne
  have hab : a ≠ b := fun h => hne (he'.trans ((congrArg (q + ·) h).trans hf'.symm))
  have hdis (i : ι) : a i = 0 ∨ b i = 0 := by simp [a, b, q]; omega
  obtain ⟨m, z, hm, hm5, hz, hsep⟩ := separate_steps d hd a b hab hdis
  have hz5 := hz.pow_of_prime (by decide : Nat.Prime 5) hm5
  have hU {w : ℂ} (hw : IsPrimitiveRoot w m) := no_primitive_zero d a b hu huv h' hm hw
  have hV {w : ℂ} (hw : IsPrimitiveRoot w m) := no_primitive_zero d b a hv huv.symm h'.symm hm hw
  have hh := congrArg (eval z) h'
  simp only [expand_eq_comp_X_pow, eval_mul, eval_comp, eval_pow, eval_X] at hh
  apply hsep
  simpa [hU hz, hV hz, hU hz5, hV hz5] using (congrArg (· = (0 : ℂ)) hh).to_iff

end TailProof.Products

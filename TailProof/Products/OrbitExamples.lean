module

public import TailProof.Choice.Joint

/-! Independent differences alone do not force independence at the first
time, even with absolute convergence and zero limit. -/

public section

namespace TailProof.Examples

open Filter

theorem initial_failure {K L : Type*} [Field K] [Field L] [Algebra K L]
    {z : ℕ → L} (hz : AlgebraicIndependent K z) :
    ∃ y : ℕ → L, y 0 = 0 ∧ (∀ n, y (n+1) = y n - z n) ∧
      AlgebraicIndependent K (fun n => y n - y (n+1)) ∧
      ¬ AlgebraicIndependent K (fun _ : Unit => y 0) := by
  let y := fun n => - ∑ i ∈ Finset.range n, z i
  have h₀ : y 0 = 0 := by simp [y]
  have h₁ (n : ℕ) : y (n+1) = y n - z n := by
    simp only [y, Finset.sum_range_succ]
    ring
  refine ⟨y, h₀, h₁, ?_, fun h => h.ne_zero () h₀⟩
  simpa only [h₁, sub_sub_cancel] using hz

theorem independent_real : ∃ v : ℕ → ℝ, AlgebraicIndependent ℚ v := by
  obtain ⟨I, v, hv⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have hI : Infinite I := by
    constructor
    intro hf
    let S := Algebra.adjoin ℚ (Set.range v)
    have : Countable S := Countable.of_equiv (MvPolynomial I ℚ) hv.1.aevalEquiv.toEquiv
    have h : Set.Countable {x : ℝ | IsAlgebraic S x} := Algebraic.countable S ℝ
    exact Set.not_countable_univ (h.mono fun x _ => hv.isAlgebraic.1 x)
  exact ⟨_, hv.1.comp (Infinite.natEmbedding I) (Infinite.natEmbedding I).injective⟩

theorem small_multiple {x a : ℝ} (hx : x ≠ 0) (ha : 0 < a) :
    ∃ q : ℚ, q ≠ 0 ∧ 0 < x * q ∧ x * q < a := by
  obtain ⟨q, hq, h⟩ := exists_rat_btwn (div_pos ha (abs_pos.mpr hx))
  have hn : q ≠ 0 := by exact_mod_cast hq.ne'
  have hp := mul_pos (abs_pos.mpr hx) hq
  have he := (lt_div_iff₀' (abs_pos.mpr hx)).mp h
  rcases lt_or_gt_of_ne hx with h' | h'
  · exact ⟨-q, neg_ne_zero.mpr hn, by simpa [abs_of_neg h'] using hp,
      by simpa [abs_of_neg h'] using he⟩
  · exact ⟨q, hn, by simpa [abs_of_pos h'] using hp, by simpa [abs_of_pos h'] using he⟩

theorem independent_small : ∃ u : ℕ → ℝ, AlgebraicIndependent ℚ u ∧
    ∀ j, 0 < u j ∧ u j < (1/2 : ℝ) ^ (j+1) := by
  obtain ⟨v, hv⟩ := independent_real
  choose q hq hp using fun j => small_multiple (hv.ne_zero j)
    (by positivity : 0 < (1/2 : ℝ) ^ (j+1))
  exact ⟨fun j => v j * q j, scaleIndependent hv q hq, hp⟩

open MvPolynomial in
theorem independent_steps {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u y : ℕ → L} (hu : AlgebraicIndependent K u)
    (hy : y 0 = 0) (hs : ∀ n, y (n+1) = u n) :
    AlgebraicIndependent K (fun n => y n - y (n+1)) := by
  let x : ℕ → MvPolynomial ℕ K := MvPolynomial.X
  let p : ℕ → MvPolynomial ℕ K := fun
    | 0 => - x 0
    | n+1 => x n - x (n+1)
  let q : ℕ → MvPolynomial ℕ K := fun n => - ∑ i ∈ Finset.range (n+1), x i
  have he : (fun i => aeval q (p i)) = x := by
    funext i
    cases i with
    | zero => simp [p, q, x]
    | succ n =>
      simp only [p, x, map_sub, aeval_X, q]
      rw [Finset.sum_range_succ _ (n+1)]
      ring
  have hi : AlgebraicIndependent K p := by
    apply AlgebraicIndependent.of_aeval (x := q)
    rw [he]
    exact algebraicIndependent_X _ _
  have hev : (fun i => aeval u (p i)) = (fun n => y n - y (n+1)) := by
    funext i
    cases i <;> simp [p, x, hy, hs]
  rw [← hev]
  exact hu.aeval_of_algebraicIndependent hi

theorem summable_initial_failure :
    ∃ y : ℕ → ℝ, y 0 = 0 ∧ (∀ j, 0 < y (j+1) ∧ y (j+1) < (1/2 : ℝ) ^ (j+1)) ∧
      AlgebraicIndependent k (fun n => ((y n - y (n+1) : ℝ) : ℂ)) ∧
      ¬ AlgebraicIndependent k (fun _ : Unit => (y 0 : ℂ)) ∧
      Tendsto y atTop (nhds 0) ∧
      Summable (fun n => |y n - y (n+1)|) ∧ HasSum (fun n => y n - y (n+1)) 0 := by
  obtain ⟨u, hu, hp⟩ := independent_small
  let y : ℕ → ℝ := fun
    | 0 => 0
    | n+1 => u n
  have h₀ : y 0 = 0 := rfl
  have hs : Summable y := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_geometric_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
    · rintro (_|j)
      · exact le_rfl
      · exact (hp j).1.le
    · rintro (_|j)
      · simp [y]
      · exact (hp j).2.le
  have hd : Summable (fun n => y n - y (n+1)) := hs.sub ((summable_nat_add_iff 1).mpr hs)
  refine ⟨y, h₀, hp, ?_, fun h => h.ne_zero () (by simp [h₀]), hs.tendsto_atTop_zero, hd.abs, ?_⟩
  · have hi := independent_steps hu h₀ (fun _ => rfl)
    exact (hi.map (f := Complex.ofRealHom.toRatAlgHom) Complex.ofReal_injective.injOn).algebraicClosure
  · apply hd.hasSum_iff.mpr
    apply tendsto_nhds_unique hd.hasSum.tendsto_sum_nat
    simpa only [Finset.sum_range_sub', h₀, zero_sub, neg_zero] using hs.tendsto_atTop_zero.neg

end TailProof.Examples

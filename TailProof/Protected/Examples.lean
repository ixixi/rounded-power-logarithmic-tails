module

public import TailProof.Optimal.Bound
public import TailProof.Products.OrbitExamples

/-!
# Two examples concerning optimal omission

Both examples use real numbers over the rational field. They concern the
abstract selection problem for sequences with independent differences.
-/

@[expose] public noncomputable section

namespace TailProof.Examples

open Set MvPolynomial

theorem headRank_zero_of_mem {I L : Type} [Field L] (K : Type) [Field K] [Algebra K L]
    (y : I → ℕ → L) (h : ∀ i, y i 0 ∈ differenceField K y) :
    headRank K y = 0 := by
  obtain ⟨B, hB, hr⟩ := headBasis K y
  have hempty : B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (hB.transcendental ⟨i, hi⟩)
      (isAlgebraic_algebraMap (A := L) (⟨y i 0, h i⟩ : differenceField K y))
  rw [← hr, hempty, ncard_empty]

/-- No row can be protected when the head rank is zero. -/
theorem all_omitted_of_rank_zero {I L K : Type} [Fintype I] [Field K] [Field L] [Algebra K L]
    (y : I → ℕ → L) (hr : headRank K y = 0) (exc : I → Option ℕ)
    (h : AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2)) :
    ∀ i, exc i ≠ none := by
  have hle := omissionsLowerBound y h
  rw [hr, Nat.sub_zero, ← Finset.card_univ] at hle
  have he := le_antisymm (Finset.card_filter_le _ _) hle
  exact fun i => Finset.card_filter_eq_iff.mp he i (Finset.mem_univ i)

/-- Recover a row from an independent head and independent increments. -/
theorem independent_running {K L : Type} [Field K] [Field L] [Algebra K L]
    {u : ℕ → L} (hu : AlgebraicIndependent K u) :
    AlgebraicIndependent K (fun n => u 0 - ∑ j ∈ Finset.range n, u (j+1)) := by
  let x : ℕ → MvPolynomial ℕ K := MvPolynomial.X
  let p : ℕ → MvPolynomial ℕ K := fun n => x 0 - ∑ j ∈ Finset.range n, x (j+1)
  let q : ℕ → MvPolynomial ℕ K := fun
    | 0 => x 0
    | j+1 => x j - x (j+1)
  have he : (fun n => aeval q (p n)) = x := by
    funext n
    simp only [p, x, map_sub, map_sum, aeval_X, q]
    rw [Finset.sum_range_sub']
    ring
  have hi : AlgebraicIndependent K p := by
    apply AlgebraicIndependent.of_aeval (x := q)
    rw [he]
    exact algebraicIndependent_X _ _
  simpa only [p, x, map_sub, map_sum, aeval_X] using hu.aeval_of_algebraicIndependent hi

theorem headRank_singleton {I K L : Type} [Field K] [Field L] [Algebra K L]
    (y : I → ℕ → L) (i : I) (hi : AlgebraicIndependent K (y i)) :
    headRank K (fun j : ({i} : Set I) => y j.val) = 1 := by
  classical
  let s := ({i} : Set I)
  let z := fun j : s => y j.val
  have hu : ∀ j : s, j.val = i := fun j => mem_singleton_iff.mp j.property
  have hs : Subsingleton s := ⟨fun a b => Subtype.ext ((hu a).trans (hu b).symm)⟩
  have he : Fintype.card s = 1 := by simp [s]
  have h := headRank_le K z
  let exc : s → Option ℕ := fun _ => none
  have hz : AlgebraicIndependent K
      (fun p : {p : s × ℕ // exc p.1 ≠ some p.2} => z p.val.1 p.val.2) := by
    simp only [z, hu]
    apply hi.comp (fun p : {p : s × ℕ // exc p.1 ≠ some p.2} => p.val.2)
    exact fun a b hab => Subtype.ext (Prod.ext (Subsingleton.elim _ _) hab)
  have hle := omissionsLowerBound z hz
  rw [he] at h hle
  have hge : 1 ≤ headRank K z := by
    apply Nat.sub_eq_zero_iff_le.mp
    simpa [exc] using hle
  exact le_antisymm h hge

/-- Each row is independent by itself. Together the two rows need one
omission apiece since their initial values are exchanged differences. -/
theorem crossed_heads :
    ∃ y : Bool → ℕ → ℝ,
      AlgebraicIndependent ℚ (fun p : Bool × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) ∧
      (∀ i, y i 0 = y (!i) 0 - y (!i) 1) ∧
      (∀ i, AlgebraicIndependent ℚ (y i)) ∧
      (∀ i, headRank ℚ (fun j : ({i} : Set Bool) => y j.val) = 1) ∧
      headRank ℚ y = 0 ∧
      (∀ exc : Bool → Option ℕ, AlgebraicIndependent ℚ
        (fun p : {p : Bool × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) →
        ∀ i, exc i ≠ none) := by
  obtain ⟨v, hv⟩ := independent_real
  let f : Bool × ℕ → ℕ := fun p => if p.1 then 2 * p.2 else 2 * p.2 + 1
  have hf : Function.Injective f := by
    rintro ⟨(_|_), i⟩ ⟨(_|_), j⟩ <;> simp [f] <;> omega
  let z := v ∘ f
  have hz : AlgebraicIndependent ℚ z := hv.comp f hf
  let y := fun i n => z (!i, 0) - ∑ j ∈ Finset.range n, z (i, j)
  have hstep (i : Bool) (n : ℕ) : y i n - y i (n+1) = z (i,n) := by
    simp only [y, Finset.sum_range_succ]
    ring
  have hc (i : Bool) : y i 0 = y (!i) 0 - y (!i) 1 := by
    rw [hstep (!i) 0]
    simp [y]
  have hrow (i : Bool) : AlgebraicIndependent ℚ (y i) := by
    let g : ℕ → Bool × ℕ := fun
      | 0 => (!i, 0)
      | j+1 => (i,j)
    have hg : Function.Injective g := by
      rintro (_|a) (_|b) <;> cases i <;> simp [g]
    simpa only [Function.comp_apply, g, y] using independent_running (hz.comp g hg)
  have hr : headRank ℚ y = 0 := by
    apply headRank_zero_of_mem
    intro i
    exact IntermediateField.subset_adjoin ℚ _ ⟨(!i, 0), (hc i).symm⟩
  refine ⟨y, ?_, hc, hrow, fun i => headRank_singleton y i (hrow i), hr,
    all_omitted_of_rank_zero y hr⟩
  simpa only [hstep] using hz

/-- The sequence with first two values x, 2x and an independent tail
has independent adjacent differences. -/
theorem independent_gap_steps {K L : Type} [Field K] [Field L] [Algebra K L]
    {u y : ℕ → L} (hu : AlgebraicIndependent K u)
    (h₀ : y 0 = u 0) (h₁ : y 1 = 2 * u 0) (hs : ∀ j, y (j+2) = u (j+1)) :
    AlgebraicIndependent K (fun n => y n - y (n+1)) := by
  let x : ℕ → MvPolynomial ℕ K := MvPolynomial.X
  let p : ℕ → MvPolynomial ℕ K := fun
    | 0 => -x 0
    | 1 => 2 * x 0 - x 1
    | n+2 => x (n+1) - x (n+2)
  let q : ℕ → MvPolynomial ℕ K := fun
    | 0 => -x 0
    | n+1 => -(2 * x 0) - ∑ j ∈ Finset.range (n+1), x (j+1)
  have he : (fun n => aeval q (p n)) = x := by
    funext n
    match n with
    | 0 => simp [p, q, x]
    | 1 =>
      simp only [p, x, map_sub, map_mul, map_ofNat, aeval_X, q]
      simp
    | n+2 =>
      simp only [p, x, map_sub, aeval_X, q]
      rw [Finset.sum_range_succ _ (n+1)]
      ring
  have hi : AlgebraicIndependent K p := by
    apply AlgebraicIndependent.of_aeval (x := q)
    rw [he]
    exact algebraicIndependent_X _ _
  have hev : (fun i => aeval u (p i)) = (fun n => y n - y (n+1)) := by
    funext n
    match n with
    | 0 => simp [p, x, h₀, h₁]; ring
    | 1 => simp [p, x, h₁, hs]
    | j+2 => simp [p, x, hs]
  rw [← hev]
  exact hu.aeval_of_algebraicIndependent hi

/-- Every individual time is independent. The first two form a dependent
pair and a single deletion restores independence of the row. -/
theorem one_row_gap :
    ∃ y : ℕ → ℝ, y 1 = 2 * y 0 ∧
      AlgebraicIndependent ℚ (fun n => y n - y (n+1)) ∧
      (∀ n, Transcendental ℚ (y n)) ∧
      ¬ AlgebraicIndependent ℚ (fun j : Fin 2 => y j.val) ∧
      AlgebraicIndependent ℚ (fun j : ℕ => if j = 0 then y 0 else y (j+1)) ∧
      headRank ℚ (fun _ : Unit => y) = 0 := by
  obtain ⟨u, hu⟩ := independent_real
  let y : ℕ → ℝ := fun
    | 0 => u 0
    | 1 => 2 * u 0
    | n+2 => u (n+1)
  refine ⟨y, rfl, independent_gap_steps hu rfl rfl (fun _ => rfl), ?_, ?_, ?_, ?_⟩
  · intro n
    match n with
    | 0 => exact hu.transcendental 0
    | 1 =>
      have h := (scaleIndependent hu (fun _ => 2) (fun _ => by norm_num)).transcendental 0
      simpa [y, mul_comm] using h
    | j+2 => exact hu.transcendental (j+1)
  · intro h
    have hi := scaleIndependent h (fun i => if i = 0 then 2 else 1)
      (fun i => by split <;> norm_num)
    apply (show (0 : Fin 2) ≠ 1 by decide)
    apply hi.injective
    simp [y, mul_comm]
  · have he : (fun j : ℕ => if j = 0 then y 0 else y (j+1)) = u := by
      funext j
      cases j <;> simp [y]
    rw [he]
    exact hu
  · apply headRank_zero_of_mem
    intro i
    have hd : y 0 - y 1 ∈ differenceField ℚ (fun _ : Unit => y) :=
      IntermediateField.subset_adjoin ℚ _ ⟨((), 0), rfl⟩
    have he : y 0 = -(y 0 - y 1) := by simp [y]; ring
    rw [he]
    exact (differenceField ℚ (fun _ : Unit => y)).neg_mem hd

end TailProof.Examples

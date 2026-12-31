module

public import Mathlib

/-! Elimination in a family of rational linear forms ordered by positive integers. -/

@[expose] public noncomputable section

namespace TailProof.Triangular

open Set Submodule

variable {I V : Type} [AddCommGroup V] [Module ℚ V]
  (num : I → ℕ) (v : I → V →ₗ[ℚ] ℚ) (z : I → V)

def cut (N : ℕ) : Submodule ℚ V where
  carrier := {x | ∀ i, N ≤ num i → v i x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add, hx i hi, hy i hi, zero_add]
  smul_mem' := by
    intro a x hx i hi
    rw [map_smul, hx i hi, smul_zero]

theorem cut_mono : Monotone (cut num v) :=
  fun _ _ h _ hx i hi => hx i (h.trans hi)

/-- Eliminate the coefficient with the largest allowed label. A missing label
requires no elimination. -/
theorem cut_eq (hnum : Function.Injective num) (hpos : ∀ i, 0 < num i)
    (htri : ∀ i j, num j < num i → v i (z j) = 0)
    (hdiag : ∀ i, v i (z i) ≠ 0) (N : ℕ) :
    cut num v N = cut num v 1 ⊔ span ℚ (z '' {i | num i < N}) := by
  apply le_antisymm
  · induction N with
    | zero => exact (cut_mono num v (Nat.zero_le 1)).trans le_sup_left
    | succ N ih =>
      let U := cut num v 1 ⊔ span ℚ (z '' {i | num i < N + 1})
      have hle : cut num v N ≤ U := ih.trans (sup_le_sup_left
        (span_mono (image_mono (fun _ h => Nat.lt_succ_of_lt h))) _)
      intro x hx
      by_cases h : ∃ i, num i = N
      · obtain ⟨i, hi⟩ := h
        let q := v i x / v i (z i)
        have ht : x - q • z i ∈ cut num v N := by
          intro j hj
          rw [map_sub, map_smul, smul_eq_mul]
          rcases hj.eq_or_lt with he | hlt
          · have hij := hnum (hi.trans he)
            subst j
            exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hdiag i)).symm
          · rw [hx j hlt, htri j i (hi.trans_lt hlt), mul_zero, sub_zero]
        have hz : z i ∈ U := (le_sup_right : span ℚ (z '' {i | num i < N + 1}) ≤ U)
          (subset_span ⟨i, Nat.lt_succ_of_le hi.le, rfl⟩)
        simpa only [sub_add_cancel] using U.add_mem (hle ht) (U.smul_mem q hz)
      · exact hle (show x ∈ cut num v N from
          fun i hi => hx i (lt_of_le_of_ne hi fun he => h ⟨i, he.symm⟩))
  · refine sup_le (fun x hx i _ => hx i (hpos i)) (span_le.mpr ?_)
    rintro _ ⟨j, hj, rfl⟩ i hi
    exact htri i j (lt_of_lt_of_le hj hi)

/-- A largest nonzero coefficient is detected by its own linear form. -/
theorem disjoint (hnum : Function.Injective num) (hpos : ∀ i, 0 < num i)
    (htri : ∀ i j, num j < num i → v i (z j) = 0)
    (hdiag : ∀ i, v i (z i) ≠ 0) :
    Disjoint (cut num v 1) (span ℚ (range z)) := by
  classical
  apply Submodule.disjoint_def.mpr
  intro x hx hz
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  by_cases hc : c.support.Nonempty
  · obtain ⟨i, hi, hmax⟩ := c.support.exists_max_image num hc
    have he := hx i (hpos i)
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem i hi] at he
    · rw [map_smul, smul_eq_mul] at he
      exact (mul_ne_zero (Finsupp.mem_support_iff.mp hi) (hdiag i) he).elim
    · intro j hj hji
      rw [map_smul, htri i j (lt_of_le_of_ne (hmax j hj) (fun he => hji (hnum he))),
        smul_zero]
  · rw [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp hc, Finset.sum_empty]

end TailProof.Triangular

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Bounds for the transcendence degree of a labelled family. -/

public section
open Set

namespace TailProof

variable {I L : Type} [Field L] (F : Type) [Field F] [Algebra F L]

/-- This bound makes conversion to natural numbers safe for finite label types. -/
theorem trdegAdjoin_le (x : I → L) :
    Algebra.trdeg F (IntermediateField.adjoin F (range x)) ≤ Cardinal.mk I := by
  let E := IntermediateField.adjoin F (range x)
  let f : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin F _ (mem_range_self i)⟩
  have he : IntermediateField.adjoin F (range f) = ⊤ := by
    apply E.lift_injective
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin, ← Set.range_comp]
    rfl
  have ha : Algebra.IsAlgebraic (Algebra.adjoin F (range f)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, he]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField F E))⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (range f)).trans Cardinal.mk_range_le

/-- An independent subfamily gives a lower bound even if other labels
coincide or the ambient family satisfies relations. -/
theorem card_le_trdegAdjoin {A : Type} [Fintype I] [Fintype A]
    (x : I → L) {y : A → L} (h : AlgebraicIndependent F y)
    (hs : range y ⊆ range x) :
    Fintype.card A ≤ Cardinal.toNat (Algebra.trdeg F (IntermediateField.adjoin F (range x))) := by
  let E := IntermediateField.adjoin F (range x)
  let f : A → E := fun i => ⟨y i, IntermediateField.subset_adjoin F _ (hs (mem_range_self i))⟩
  have hf : AlgebraicIndependent F f := AlgebraicIndependent.of_comp E.val h
  have ht := (trdegAdjoin_le F x).trans_lt (Cardinal.lt_aleph0_of_finite _)
  simpa only [Cardinal.mk_fintype, Cardinal.toNat_natCast] using
    Cardinal.toNat_le_toNat hf.cardinalMk_le_trdeg ht

open Filter Polynomial

/-- A polynomial relation over an increasing union already holds over every
sufficiently large stage. Its finitely many coefficients descend together. -/
theorem eventually_algebraic {K : Type} [Field K] [Algebra K L]
    (E : ℕ → IntermediateField K L) (h : Monotone E) {z : L}
    (hz : IsAlgebraic ↥(⨆ n, E n) z) :
    ∀ᶠ n in atTop, IsAlgebraic (E n) z := by
  classical
  obtain ⟨p, hp, hpz⟩ := hz
  let q := p.map (algebraMap ↥(⨆ n, E n) L)
  have hq : q ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (algebraMap ↥(⨆ n, E n) L).injective).mpr hp
  have hc : ∀ᶠ n in atTop, ∀ a ∈ (q.coeffs : Set L), a ∈ E n := by
    apply (eventually_all_finite q.coeffs.finite_toSet).mpr
    intro a ha
    obtain ⟨j, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    have hj := (p.coeff j).property
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed h.directed_le,
      mem_iUnion] at hj
    obtain ⟨m, hm⟩ := hj
    filter_upwards [eventually_ge_atTop m] with n hn
    unfold q
    rw [Polynomial.coeff_map]
    exact h hn hm
  filter_upwards [hc] with n hn
  have hq' : q ∈ Polynomial.lifts (algebraMap (E n) L) :=
    (Polynomial.lifts_iff_coeffs_subset_range q).mpr fun a ha => ⟨⟨a, hn a ha⟩, rfl⟩
  obtain ⟨r, hr⟩ := (Polynomial.mem_lifts q).mp hq'
  refine ⟨r, fun h => hq (by rw [← hr, h, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.aeval_map_algebraMap L z r, hr]
  exact (Polynomial.aeval_map_algebraMap L z p).trans hpz

theorem algebraic_descends {K : Type} [Field K] [Algebra K L]
    (E : ℕ → IntermediateField K L) (h : Monotone E) {z : L}
    (hz : IsAlgebraic ↥(⨆ n, E n) z) :
    ∃ n, IsAlgebraic (E n) z :=
  (eventually_algebraic E h hz).exists

end TailProof

module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# A finite criterion for protecting prescribed rows

A set of labels is tight if its nullity equals the number of unprotected
rows that it meets. Intersecting two tight sets preserves all their common
unprotected rows. This gives a direct deletion proof of the criterion.
-/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I X : Type} (M : Matroid X) {S T : Set X}

/-- Nullity, used only on finite sets of labels. -/
def labelNullity (T : Set X) : ℕ := T.ncard - (M.eRk T).toNat

theorem castLabelNullity (hT : T.Finite) :
    (labelNullity M T : ℕ∞) = T.encard - M.eRk T := by
  rw [labelNullity, ENat.natCast_sub, hT.cast_ncard_eq, ENat.natCast_toNat]
  exact ((M.eRk_le_encard T).trans_lt hT.encard_lt_top).ne

theorem labelNullity_zero (hT : T.Finite) :
    labelNullity M T = 0 ↔ M.Indep T := by
  rw [← ENat.natCast_inj, castLabelNullity M hT, Nat.cast_zero,
    tsub_eq_zero_iff_le, Matroid.indep_iff_eRk_eq_encard_of_finite hT]
  exact ⟨fun h => le_antisymm (M.eRk_le_encard T) h, fun h => h.ge⟩

private theorem rank_cast (hT : T.Finite) :
    ((M.eRk T).toNat : ℕ∞) = M.eRk T :=
  ENat.natCast_toNat ((M.eRk_le_encard T).trans_lt hT.encard_lt_top).ne

private theorem rank_le (hT : T.Finite) : (M.eRk T).toNat ≤ T.ncard := by
  rw [← ENat.natCast_le_natCast, rank_cast M hT, hT.cast_ncard_eq]
  exact M.eRk_le_encard T

theorem labelNullity_supermodular (hS : S.Finite) (hT : T.Finite) :
    labelNullity M S + labelNullity M T ≤ labelNullity M (S ∩ T) + labelNullity M (S ∪ T) := by
  have hi : (S ∩ T).Finite := hS.subset inter_subset_left
  have hu := hS.union hT
  have h : (M.eRk (S ∩ T)).toNat + (M.eRk (S ∪ T)).toNat ≤
      (M.eRk S).toNat + (M.eRk T).toNat := by
    rw [← ENat.natCast_le_natCast, Nat.cast_add, Nat.cast_add, rank_cast M hi, rank_cast M hu,
      rank_cast M hS, rank_cast M hT]
    exact M.eRk_inter_add_eRk_union_le S T
  have := ncard_union_add_ncard_inter S T hS hT
  have hs := rank_le M hS
  have ht := rank_le M hT
  unfold labelNullity
  omega

variable (row : X → I)

private def available (P : Set I) (U : Set X) : Set I := row '' U \ P

private theorem avail_finite (P : Set I) (hT : T.Finite) : (available row P T).Finite :=
  (hT.image row).sdiff

private theorem tight_inter {P : Set I} {U V : Set X}
    (hf : T.Finite) (h : ∀ W ⊆ T, labelNullity M W ≤ (available row P W).ncard)
    (hu : U ⊆ T) (hv : V ⊆ T)
    (heu : labelNullity M U = (available row P U).ncard)
    (hev : labelNullity M V = (available row P V).ncard) :
    labelNullity M (U ∩ V) = (available row P (U ∩ V)).ncard ∧
      available row P U ∩ available row P V ⊆ available row P (U ∩ V) := by
  have hi : available row P (U ∩ V) ⊆ available row P U ∩ available row P V :=
    fun _ hx => ⟨⟨image_mono inter_subset_left hx.1, hx.2⟩,
      image_mono inter_subset_right hx.1, hx.2⟩
  have hun : available row P (U ∪ V) = available row P U ∪ available row P V := by
    simp only [available, image_union, union_sdiff_distrib]
  have hfu := hf.subset hu
  have hfv := hf.subset hv
  have hu' := avail_finite row P hfu
  have hv' := avail_finite row P hfv
  have hi' := hu'.inter_of_left (available row P V)
  have hs := labelNullity_supermodular M hfu hfv
  have hn := ncard_union_add_ncard_inter _ _ hu' hv'
  have hi₁ := h (U ∩ V) (inter_subset_left.trans hu)
  have hi₂ := h (U ∪ V) (union_subset hu hv)
  rw [hun] at hi₂
  have hi₃ := ncard_le_ncard hi hi'
  refine ⟨by omega, ?_⟩
  exact (eq_of_subset_of_ncard_le hi (by omega) hi').symm.subset

private theorem common_label {P : Set I} {i : I}
    (hf : T.Finite) (h : ∀ W ⊆ T, labelNullity M W ≤ (available row P W).ncard)
    (hi : i ∈ available row P T) :
    ∃ x ∈ T, row x = i ∧ ∀ W ⊆ T, i ∈ available row P W →
      labelNullity M W = (available row P W).ncard → x ∈ W := by
  let C := {W : Set X | W ⊆ T ∧ i ∈ available row P W ∧
    labelNullity M W = (available row P W).ncard}
  by_cases hc : C.Nonempty
  · have hfc : C.Finite := hf.powerset.subset fun _ hw => hw.1
    obtain ⟨U, hu, hmin⟩ := Set.exists_min_image C Set.ncard hfc hc
    obtain ⟨x, hx, hr⟩ := hu.2.1.1
    refine ⟨x, hu.1 hx, hr, ?_⟩
    intro W hw hiw he
    obtain ⟨h₁, h₂⟩ := tight_inter M row hf h hu.1 hw hu.2.2 he
    have hm := hmin (U ∩ W) ⟨inter_subset_left.trans hu.1, h₂ ⟨hu.2.1, hiw⟩, h₁⟩
    have heq := eq_of_subset_of_ncard_le inter_subset_left hm (hf.subset hu.1)
    exact (show x ∈ U ∩ W from heq.symm ▸ hx).2
  · obtain ⟨x, hx, hr⟩ := hi.1
    exact ⟨x, hx, hr, fun W hw hiw he => (hc ⟨W, hw, hiw, he⟩).elim⟩

/-- A finite set of labels satisfying all the nullity inequalities can
be made independent by deleting at most one label per unprotected row. -/
theorem finiteProtection (P : Set I) (T : Set X) (hf : T.Finite)
    (h : ∀ W ⊆ T, labelNullity M W ≤ (row '' W \ P).ncard) :
    ∃ D ⊆ T, InjOn row D ∧ (∀ x ∈ D, row x ∉ P) ∧ M.Indep (T \ D) := by
  classical
  by_cases ht : M.Indep T
  · exact ⟨∅, empty_subset _, injOn_empty _, by simp, by simpa⟩
  have hp : (available row P T).Nonempty := by
    by_contra e
    have he := Set.not_nonempty_iff_eq_empty.mp e
    have hz : labelNullity M T ≤ (available row P T).ncard := h T Subset.rfl
    rw [he, ncard_empty] at hz
    exact ht ((labelNullity_zero M hf).mp (Nat.eq_zero_of_le_zero hz))
  obtain ⟨i, hi⟩ := hp
  obtain ⟨x, hx, hr, hc⟩ := common_label M row hf h hi
  have h' : ∀ W ⊆ T \ {x}, labelNullity M W ≤ (row '' W \ insert i P).ncard := by
    intro W hw
    have hw' := hw.trans sdiff_subset
    have he : row '' W \ insert i P = available row P W \ {i} := by
      ext j
      simp [available, and_assoc, and_comm]
    rw [he]
    have hl : labelNullity M W ≤ (available row P W).ncard := h W hw'
    by_cases hiw : i ∈ available row P W
    · have hn : labelNullity M W ≠ (available row P W).ncard :=
        fun heq => (hw (hc W hw' hiw heq)).2 rfl
      have := ncard_sdiff_singleton_add_one hiw (avail_finite row P (hf.subset hw'))
      omega
    · rwa [sdiff_singleton_eq_self hiw]
  obtain ⟨D, hd, hinj, hout, hind⟩ := finiteProtection (insert i P) (T \ {x}) hf.sdiff h'
  refine ⟨insert x D, insert_subset hx (hd.trans sdiff_subset), ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rcases mem_insert_iff.mp hu with rfl | hdu <;> rcases mem_insert_iff.mp hv with rfl | hdv
    · rfl
    · exact (hout v hdv (mem_insert_iff.mpr (.inl (huv.symm.trans hr)))).elim
    · exact (hout u hdu (mem_insert_iff.mpr (.inl (huv.trans hr)))).elim
    · exact hinj hdu hdv huv
  · intro u hu
    rcases mem_insert_iff.mp hu with rfl | hdu
    · exact hr.symm ▸ hi.2
    · exact fun hu' => hout u hdu (mem_insert_of_mem _ hu')
  · rwa [show T \ insert x D = (T \ {x}) \ D by ext; simp [and_assoc]]
termination_by T.ncard
decreasing_by exact ncard_sdiff_singleton_lt_of_mem hx hf

end TailProof

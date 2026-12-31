module

public import TailProof.Optimal.Finite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic

/-! # Compactness for protected rows -/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I X : Type} (M : Matroid X) [M.Finitary] (row : X → I) (P : Set I)

/-- The finite nullity criterion works on any finitary matroid, with no
bound on the number of rows. -/
theorem simultaneousProtection
    (h : ∀ T : Set X, T.Finite → labelNullity M T ≤ (row '' T \ P).ncard) :
    ∃ D : Set X, InjOn row D ∧ (∀ x ∈ D, row x ∉ P) ∧ M.Indep Dᶜ := by
  classical
  let ok (T : Finset X) (b : T → Bool) : Prop :=
    ∃ D : Set X, InjOn row D ∧ (∀ x ∈ D, row x ∉ P) ∧
      M.Indep (↑T \ D) ∧ ∀ x : T, b x = true ↔ x.val ∈ D
  let C (T : Finset X) : Set (X → Bool) := {c | ok T (fun x => c x.val)}
  have closed : ∀ T, IsClosed (C T) := by
    intro T
    exact (Set.toFinite {b | ok T b}).isClosed.preimage
      (show Continuous (fun (c : X → Bool) (x : T) => c x.val) from
        continuous_pi fun x => continuous_apply x.val)
  have finite : ∀ F : Finset (Finset X), (⋂ T ∈ F, C T).Nonempty := by
    intro F
    let U := F.biUnion id
    obtain ⟨D, _, hi, hp, hd⟩ := finiteProtection M row P ↑U U.finite_toSet
      (fun W hw => h W (U.finite_toSet.subset hw))
    refine ⟨fun x => decide (x ∈ D), mem_iInter₂.mpr ?_⟩
    intro T ht
    refine ⟨D, hi, hp, hd.subset ?_, fun x => by simp⟩
    exact fun x hx => ⟨Finset.mem_biUnion.mpr ⟨T, ht, hx.1⟩, hx.2⟩
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty closed finite
  let D := {x | c x = true}
  have localOK (T : Finset X) : InjOn row (↑T ∩ D) ∧
      (∀ x ∈ ↑T ∩ D, row x ∉ P) ∧ M.Indep (↑T \ D) := by
    obtain ⟨U, hi, hp, hu, he⟩ := mem_iInter.mp hc T
    have hs : ↑T ∩ D ⊆ U := fun x hx => (he ⟨x, hx.1⟩).mp hx.2
    refine ⟨hi.mono hs, fun x hx => hp x (hs hx), hu.subset ?_⟩
    exact fun x hx => ⟨hx.1, fun hxu => hx.2 ((he ⟨x, hx.1⟩).mpr hxu)⟩
  refine ⟨D, ?_, ?_, Matroid.indep_of_forall_finite_subset_indep _ ?_⟩
  · intro x hx y hy hr
    exact (localOK {x, y}).1 ⟨by simp, hx⟩ ⟨by simp, hy⟩ hr
  · intro x hx
    exact (localOK {x}).2.1 x ⟨by simp, hx⟩
  · intro T ht hf
    exact (localOK hf.toFinset).2.2.subset fun x hx => ⟨hf.mem_toFinset.mpr hx, ht hx⟩

/-- Encoding the deleted labels by options remembers whether a row lost
a label at all. -/
theorem encodeOmissions {D : Set (I × ℕ)} (hi : InjOn Prod.fst D)
    (hp : ∀ x ∈ D, x.1 ∉ P) :
    ∃ exc : I → Option ℕ, (∀ i ∈ P, exc i = none) ∧
      ∀ p : I × ℕ, exc p.1 = some p.2 ↔ p ∈ D := by
  classical
  have aux : ∀ i, ∃ e : Option ℕ, (i ∈ P → e = none) ∧ ∀ t, e = some t ↔ (i, t) ∈ D := by
    intro i
    by_cases h : ∃ t, (i, t) ∈ D
    · obtain ⟨t, ht⟩ := h
      refine ⟨some t, fun h => (hp _ ht h).elim, fun u => ?_⟩
      constructor
      · intro he
        exact Option.some.inj he ▸ ht
      · intro hu
        exact congrArg some (congrArg Prod.snd (hi ht hu rfl))
    · push Not at h
      exact ⟨none, fun _ => rfl, fun t => by simp [h t]⟩
  obtain ⟨exc, he⟩ := Classical.axiomOfChoice aux
  exact ⟨exc, fun i => (he i).1, fun p => (he p.1).2 p.2⟩

end TailProof

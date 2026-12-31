module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Preorder.Finite

/-!
# A matroid on the protected rows

The available bounds on intersections come from a submodular function that
need not be monotone. Its minimum over all supersets is the rank function.
-/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I : Type} [Finite I] (t : Set I → ℕ) (ht : ∀ A, t A ≤ A.ncard)
  (hsub : ∀ A B, t (A ∩ B) + t (A ∪ B) ≤ t A + t B)

include ht hsub in
/-- Testing supersets suffices since adding one row costs at most one. -/
theorem protection_supersets (P : Set I) :
    (∀ A, P ⊆ A → P.ncard ≤ t A) ↔ ∀ A, (P ∩ A).ncard ≤ t A := by
  constructor
  · intro h A
    have h₁ := h (A ∪ (P \ A)) (by grind)
    have h₂ := hsub A (P \ A)
    have h₃ := ht (P \ A)
    have h₄ := ncard_inter_add_ncard_sdiff_eq_ncard P A
    omega
  · intro h A hPA
    simpa only [inter_eq_self_of_subset_left hPA] using h A

include ht hsub in
/-- A maximal tight superset contains exactly the elements that cannot
increase the size of the current independent set by insertion. -/
theorem protection_closure (P : Set I) (hp : ∀ A, P ⊆ A → P.ncard ≤ t A) :
    ∃ A, P ⊆ A ∧ t A = P.ncard ∧
      ∀ x ∉ A, ∀ B, insert x P ⊆ B → (insert x P).ncard ≤ t B := by
  let C := {A : Set I | P ⊆ A ∧ t A = P.ncard}
  have hne : C.Nonempty := ⟨P, Subset.rfl, le_antisymm (ht P) (hp P Subset.rfl)⟩
  obtain ⟨A, ⟨hPA, hA⟩, hmax⟩ := (toFinite C).exists_maximal hne
  refine ⟨A, hPA, hA, ?_⟩
  intro x hx B hB
  have hxB := hB (mem_insert x P)
  have hi := hp (A ∩ B) (subset_inter hPA ((subset_insert x P).trans hB))
  have hu := hp (A ∪ B) (hPA.trans subset_union_left)
  have hs := hsub A B
  rw [ncard_insert_of_notMem (fun h => hx (hPA h))]
  by_contra! hn
  have hm : A ∪ B ⊆ A := @hmax (A ∪ B) ⟨hPA.trans subset_union_left, by omega⟩ subset_union_left
  exact hx (hm (Or.inr hxB))

/-- The matroid induced by the bounds on all protected intersections. -/
def protectedMatroid : Matroid I :=
  (IndepMatroid.ofFinite (finite_univ : (univ : Set I).Finite)
    (fun P => ∀ A, P ⊆ A → P.ncard ≤ t A)
    (by simp)
    (by
      intro P Q hQ hPQ A hPA
      have h := (protection_supersets t ht hsub Q).mp hQ A
      exact (ncard_le_ncard (subset_inter hPQ hPA)).trans h)
    (by
      intro P Q hP hQ hlt
      obtain ⟨A, hPA, hA, hnext⟩ := protection_closure t ht hsub P hP
      have hn : ¬ Q ⊆ A := fun h => hlt.not_ge ((hQ A h).trans_eq hA)
      obtain ⟨x, hxQ, hxA⟩ := not_subset.mp hn
      exact ⟨x, hxQ, fun h => hxA (hPA h), hnext x hxA⟩)
    (by intro S _; exact subset_univ S)).matroid

theorem protectedMatroid_ground : (protectedMatroid t ht hsub).E = univ := rfl

theorem protectedMatroid_indep_iff (P : Set I) :
    (protectedMatroid t ht hsub).Indep P ↔ ∀ A, (P ∩ A).ncard ≤ t A :=
  protection_supersets t ht hsub P

/-- Compute the rank using a basis and a tight superset of that basis. -/
theorem protectedMatroid_rk (P : Set I) :
    ((protectedMatroid t ht hsub).eRk P).toNat = ⨅ A : {A : Set I // P ⊆ A}, t A.val := by
  obtain ⟨B, hb⟩ := (protectedMatroid t ht hsub).exists_isBasis P
    (by rw [protectedMatroid_ground]; exact subset_univ _)
  rw [← hb.encard_eq_eRk]
  change B.ncard = _
  have hB : ∀ A, B ⊆ A → B.ncard ≤ t A := hb.indep
  obtain ⟨A, hBA, hA, hnext⟩ := protection_closure t ht hsub B hB
  have hPA : P ⊆ A := by
    intro x hx
    by_contra hn
    exact hn (hBA (hb.mem_of_insert_indep hx (hnext x hn)))
  let _ : Nonempty {A : Set I // P ⊆ A} := ⟨⟨P, Subset.rfl⟩⟩
  refine le_antisymm (le_ciInf fun C => hB C.val (hb.subset.trans C.property)) ?_
  exact (ciInf_le' (fun C : {C : Set I // P ⊆ C} => t C.val) ⟨A, hPA⟩).trans_eq hA

theorem protectedMatroid_rk_univ :
    ((protectedMatroid t ht hsub).eRk univ).toNat = t univ := by
  rw [protectedMatroid_rk]
  let _ : Nonempty {A : Set I // univ ⊆ A} := ⟨⟨univ, Subset.rfl⟩⟩
  refine le_antisymm (ciInf_le' (fun C : {C : Set I // univ ⊆ C} => t C.val) ⟨univ, Subset.rfl⟩) (le_ciInf fun A => ?_)
  rw [Set.eq_univ_of_univ_subset A.property]

end TailProof

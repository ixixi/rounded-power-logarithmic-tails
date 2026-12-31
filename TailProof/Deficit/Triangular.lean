module

public import TailProof.Deficit.Stabilization

/-! Passing from independent edges to their right endpoints, with the
initial vertices and all inactive edges in the coefficient field. -/

public section

open Set IntermediateField

namespace TailProof

variable {I F L : Type} [Field F] [Field L] [Algebra F L]

/-- With the edge at `p` withheld, every vertex up to its right endpoint,
except that endpoint itself, is still generated. -/
theorem vertex_mem_without_edge (y : I × ℕ → L) (A : Set (I × ℕ))
    (h0 : ∀ i, y (i, 0) ∈ range (algebraMap F L))
    (hd : ∀ p ∉ A, y p - y (p.1, p.2 + 1) ∈ range (algebraMap F L))
    (p : I × ℕ) (x : I × ℕ) (hx : x.2 ≤ p.2 + 1) (hne : x ≠ (p.1, p.2 + 1)) :
    y x ∈ adjoin F ((fun q : I × ℕ => y q - y (q.1, q.2 + 1)) '' (A \ {p})) := by
  let W := adjoin F ((fun q : I × ℕ => y q - y (q.1, q.2 + 1)) '' (A \ {p}))
  change y x ∈ W
  obtain ⟨i, r⟩ := x
  induction r with
  | zero =>
    obtain ⟨a, ha⟩ := h0 i
    rw [← ha]
    exact W.algebraMap_mem a
  | succ r ih =>
    change r + 1 ≤ p.2 + 1 at hx
    have ht : y (i, r) ∈ W := ih (show r ≤ p.2 + 1 by omega) fun e =>
      (show r ≠ p.2 + 1 by omega) (Prod.mk.inj e).2
    have he : y (i, r) - y (i, r + 1) ∈ W := by
      by_cases ha : (i, r) ∈ A
      · have hn : (i, r) ≠ p := fun e =>
          hne (congrArg (fun q : I × ℕ => (q.1, q.2 + 1)) e)
        exact subset_adjoin F _ ⟨(i, r), ⟨ha, hn⟩, rfl⟩
      · obtain ⟨a, ha⟩ := hd (i, r) ha
        exact ha ▸ W.algebraMap_mem a
    simpa using W.sub_mem ht he

/-- A triangular change of variables on arbitrary finite sets of right
endpoints. The induction removes a vertex of greatest time. -/
theorem independentRightVertices (y : I × ℕ → L) (A : Set (I × ℕ))
    (h0 : ∀ i, y (i, 0) ∈ range (algebraMap F L))
    (hd : ∀ p ∉ A, y p - y (p.1, p.2 + 1) ∈ range (algebraMap F L))
    (hi : AlgebraicIndepOn F (fun p => y p - y (p.1, p.2 + 1)) A)
    (S : Finset (I × ℕ))
    (hs : ∀ q ∈ S, ∃ p ∈ A, q = (p.1, p.2 + 1)) :
    AlgebraicIndepOn F y (S : Set (I × ℕ)) := by
  classical
  let z := fun p : I × ℕ => y p - y (p.1, p.2 + 1)
  induction S using Finset.induction_on_max_value (Prod.snd : I × ℕ → ℕ) with
  | empty =>
    rw [Finset.coe_empty]
    exact algebraicIndependent_empty_type_iff.mpr (algebraMap F L).injective
  | insert q S hn hmax ih =>
    obtain ⟨p, hp, rfl⟩ := hs q (Finset.mem_insert_self _ _)
    have hh := ih fun i he => hs i (Finset.mem_insert_of_mem he)
    rw [Finset.coe_insert]
    apply hh.insert
    rw [← IntermediateField.transcendental_adjoin_iff]
    have hsub : adjoin F (y '' (S : Set (I × ℕ))) ≤ adjoin F (z '' (A \ {p})) := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact vertex_mem_without_edge y A h0 hd p x (hmax x hx) (fun e => hn (e ▸ hx))
    have ht : Transcendental (adjoin F (z '' (A \ {p}))) (z p) := by
      have hz : AlgebraicIndepOn F z (insert p (A \ {p})) := by
        rw [show insert p (A \ {p}) = A by ext a; by_cases e : a = p <;> simp [e, hp]]
        exact hi
      rw [IntermediateField.transcendental_adjoin_iff]
      exact ((AlgebraicIndepOn.insert_iff (by simp : p ∉ A \ {p})).mp hz).2
    have hv := vertex_mem_without_edge y A h0 hd p p (by omega)
      (fun e => (show p.2 ≠ p.2 + 1 by omega) (congrArg Prod.snd e))
    intro ha
    apply ht
    have ha' : IsAlgebraic (adjoin F (z '' (A \ {p}))) (y (p.1, p.2 + 1)) :=
      IsAlgebraic.tower_top_of_subalgebra_le
        (A := (adjoin F (y '' (S : Set (I × ℕ)))).toSubalgebra)
        (B := (adjoin F (z '' (A \ {p}))).toSubalgebra) hsub ha
    exact (isAlgebraic_algebraMap (⟨y p, hv⟩ : adjoin F (z '' (A \ {p})))).sub ha'

end TailProof

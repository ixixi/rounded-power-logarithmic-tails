module

public import TailProof.Ordered.Basic
public import TailProof.Ordered.Rays
public import TailProof.Coefficients.Final

/-! A common choice of omissions for the increasing logarithmic fields. -/

public section

open Set OrbitProof

namespace TailProof

/-- At a fixed cut all the representative products can be appended, including
the ones in rows outside `R`. -/
theorem appendRepresentatives (R : Set J) (exc : R → Option ℕ) (N : ℕ)
    (h : AlgebraicIndependent (mixedField R N) (orderedLogs R exc N)) :
    AlgebraicIndependent (logField R N) (orderedFamily R exc N) := by
  let := (IntermediateField.inclusion
    (show logField R N ≤ mixedField R N from le_sup_right)).toAlgebra
  have : IsScalarTower (logField R N) (mixedField R N) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : range (fun d : J => (M d.val : ℂ)) ⊆ range (algebraMap (mixedField R N) ℂ) := by
    rintro _ ⟨d, rfl⟩
    have hd : (M d.val : ℂ) ∈ mixedField R N :=
      (show orbitField ≤ mixedField R N from le_sup_left) (product_mem_field d.property.1)
    exact ⟨⟨_, hd⟩, rfl⟩
  have hi := (logField_productAI R N).sumElim_of_tower hm h
  apply (algebraicIndependent_equiv (Equiv.sumComm (OrderedKept R exc N) J)).mp
  have he : orderedFamily R exc N ∘ Equiv.sumComm (OrderedKept R exc N) J =
      Sum.elim (orderedLogs R exc N) (fun d : J => (M d.val : ℂ)) := by
    funext i
    cases i <;> rfl
  rwa [he]

/-- The logarithm assertion with the perturbation field replaced by any
intermediate field it contains. The choice may depend on that field. -/
theorem orderedLogsProtected (R : Set J) (B : Set R) (K : IntermediateField k ℂ)
    (hK : K ≤ orbitField)
    (hb : AlgebraicIndependent (IntermediateField.adjoin ↥(K ⊔ logField R 1)
        (range (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2 + 1) : ℂ))))
      (fun b : B => (Y b.val.val 0 : ℂ))) :
    ∃ exc : R → Option ℕ, (∀ b ∈ B, exc b = none) ∧ ∀ N : ℕ, 1 ≤ N →
      AlgebraicIndependent ↥(K ⊔ logField R N) (orderedLogs R exc N) := by
  let m : R × ℕ → ℕ := fun p => p.1.val.val * 5 ^ p.2
  have hm : ∀ i t, m (i, t - 1) ≤ m (i, t) :=
    fun i t => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le t 1))
  obtain ⟨exc, hB, _, hc⟩ := chooseOrderedProtected
    (fun i : R => fun t => (Y i.val t : ℂ)) B m hm (sup_differences R K hK) hb
  refine ⟨exc, hB, fun N _ => ?_⟩
  rw [sup_logField_eq R N K]
  exact hc N

/-- Preserve every vertex in the designated rows whenever their initial
logarithms are independent over the base field with all differences adjoined. -/
theorem orderedJointProtected (R : Set J) (B : Set R)
    (hb : AlgebraicIndependent (IntermediateField.adjoin (mixedField R 1)
        (range (fun p : R × ℕ => (Y p.1.val p.2 : ℂ) - (Y p.1.val (p.2 + 1) : ℂ))))
      (fun b : B => (Y b.val.val 0 : ℂ))) :
    ∃ exc : R → Option ℕ, (∀ b ∈ B, exc b = none) ∧ ∀ N : ℕ, 1 ≤ N →
      AlgebraicIndependent (mixedField R N) (orderedLogs R exc N) ∧
      AlgebraicIndependent (logField R N) (orderedFamily R exc N) := by
  obtain ⟨exc, hB, hc⟩ := orderedLogsProtected R B orbitField le_rfl hb
  exact ⟨exc, hB, fun N hN => ⟨hc N hN, appendRepresentatives R exc N (hc N hN)⟩⟩

/-- One choice of at most one omission per row works at every positive
threshold, simultaneously with every representative product. -/
theorem orderedJoint (R : Set J) :
    ∃ exc : R → Option ℕ, ∀ N : ℕ, 1 ≤ N →
      AlgebraicIndependent (mixedField R N) (orderedLogs R exc N) ∧
      AlgebraicIndependent (logField R N) (orderedFamily R exc N) := by
  obtain ⟨exc, _, h⟩ := orderedJointProtected R ∅ algebraicIndependent_empty_type
  exact ⟨exc, h⟩

/-- Each retained vertex at the cut gives an independent pair after scaling
the representative product to the product at that vertex. -/
theorem pairAtCut {R : Set J} {exc : R → Option ℕ} {N : ℕ}
    (h : AlgebraicIndependent (logField R N) (orderedFamily R exc N))
    (d : R) (r : ℕ) (hr : exc d ≠ some r) (hN : N ≤ d.val.val * 5 ^ (r - 1)) :
    AlgebraicIndependent (logField R N) ![(X d.val r : ℂ), (Y d.val r : ℂ)] := by
  let p : OrderedKept R exc N := ⟨(d, r), hr, hN⟩
  let f : Fin 2 → J ⊕ OrderedKept R exc N := ![Sum.inl d.val, Sum.inr p]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  obtain ⟨c, hc, he⟩ := X_eq_mul d.val r
  let u : Fin 2 → logField R N := ![algebraMap k (logField R N) c, 1]
  have hu : ∀ i, u i ≠ 0 := by
    intro i
    fin_cases i
    · exact (map_ne_zero (algebraMap k (logField R N))).mpr hc
    · exact one_ne_zero
  have e : ![(X d.val r : ℂ), (Y d.val r : ℂ)] = fun i =>
      (orderedFamily R exc N ∘ f) i * algebraMap (logField R N) ℂ (u i) := by
    funext i
    fin_cases i
    · exact he
    · simp [f, orderedFamily, orderedLogs, p, u]
  rw [e]
  exact scaleIndependent (h.comp f hf) u hu

/-- For positive times the threshold at the vertex is one fifth of its index. -/
theorem singleCut_eq_div (d r : ℕ) (hr : 1 ≤ r) :
    d * 5 ^ (r - 1) = d * 5 ^ r / 5 := by
  cases r with
  | zero => omega
  | succ r => rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]

/-- In each row at least one of the first two times survives. Every surviving
pair is independent even at its own threshold. -/
theorem singleRow (R : Set J) :
    ∃ exc : R → Option ℕ, ∀ d : R, (exc d ≠ some 0 ∨ exc d ≠ some 1) ∧
      ∀ r, exc d ≠ some r → AlgebraicIndependent (logField R (d.val.val * 5 ^ (r - 1)))
        ![(X d.val r : ℂ), (Y d.val r : ℂ)] := by
  obtain ⟨exc, hc⟩ := orderedJoint R
  refine ⟨exc, fun d => ⟨?_, ?_⟩⟩
  · by_cases he : exc d = some 0
    · exact Or.inr (by simp [he])
    · exact Or.inl he
  · intro r hr
    have hn : 1 ≤ d.val.val * 5 ^ (r - 1) :=
      Nat.mul_pos d.val.property.1 (pow_pos (by decide) _)
    exact pairAtCut (hc _ hn).2 d r hr le_rfl

end TailProof

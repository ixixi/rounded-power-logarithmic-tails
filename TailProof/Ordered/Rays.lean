module

public import TailProof.Ordered.Select

/-!
# Keeping specified rays intact

Attach an extra edge with values `y i 0` and zero at the start of every
protected ray. Independent endpoints cannot take the zero value. The first
ordinary edge must then point forward, forcing every later edge to do so.
-/

public section

open Set

namespace TailProof

variable {I K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The ordinary edges cover all but at most one vertex per row. The extra
edges make coverage complete on the designated rows. -/
theorem protectedVertices (B : Set I) (c : I × ℕ → Bool)
    (h : Function.Injective (Sum.elim (fun b : B => (b.val, 0)) (endpoint c))) :
    ∃ exc : I → Option ℕ, (∀ i ∈ B, exc i = none) ∧
      ∀ p : I × ℕ, exc p.1 ≠ some p.2 →
        p ∈ range (Sum.elim (fun b : B => (b.val, 0)) (endpoint c)) := by
  classical
  have hj : Function.Injective (endpoint c) := by
    intro p q hp
    have he : (Sum.inr p : B ⊕ (I × ℕ)) = Sum.inr q := h hp
    exact Sum.inr.inj he
  obtain ⟨e, he⟩ := omittedTimes hj
  refine ⟨fun i => if i ∈ B then none else e i, fun i hi => ite_eq_left hi, ?_⟩
  rintro ⟨i, t⟩ ht
  by_cases hi : i ∈ B
  · cases t with
    | zero => exact ⟨.inl ⟨i, hi⟩, rfl⟩
    | succ t =>
      have h0 : (i, 0) ∉ range (endpoint c) := by
        rintro ⟨p, hp⟩
        have heq : (Sum.inr p : B ⊕ (I × ℕ)) = Sum.inl ⟨i, hi⟩ := h hp
        cases heq
      obtain ⟨p, hp⟩ := coversLater hj h0 (t + 1) (Nat.succ_pos _)
      exact ⟨.inr p, hp⟩
  · have hn : e i ≠ some t := by simpa [hi] using ht
    obtain ⟨p, hp⟩ := (he i t).mp hn
    exact ⟨.inr p, hp⟩

/-- One set of omissions for all thresholds, with no omissions on the
specified rows. Their initial values are assumed independent over all
differences. An extra edge receives the number of the first ordinary edge. -/
theorem chooseOrderedProtected (y : I → ℕ → L) (B : Set I)
    (m : I × ℕ → ℕ) (hm : ∀ i t, m (i, t - 1) ≤ m (i, t))
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)))
    (hb : AlgebraicIndependent (IntermediateField.adjoin K
        (range (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))))
      (fun b : B => y b.val 0)) :
    ∃ exc : I → Option ℕ, (∀ i ∈ B, exc i = none) ∧
      AlgebraicIndependent K (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) ∧
      ∀ N : ℕ, AlgebraicIndependent (IntermediateField.adjoin K
          ((fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) '' {p | m p < N}))
        (fun p : {p : I × ℕ // exc p.1 ≠ some p.2 ∧ N ≤ m (p.1, p.2 - 1)} =>
          y p.val.1 p.val.2) := by
  let a : B ⊕ (I × ℕ) → L := Sum.elim (fun b => y b.val 0) (fun p => y p.1 p.2)
  let b : B ⊕ (I × ℕ) → L := Sum.elim (fun _ => 0) (fun p => y p.1 (p.2 + 1))
  let n : B ⊕ (I × ℕ) → ℕ := Sum.elim (fun b => m (b.val, 0)) m
  have hab : AlgebraicIndependent K (fun i => a i - b i) := by
    have he : (fun i => a i - b i) = Sum.elim (fun d : B => y d.val 0)
        (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) := by
      funext i
      cases i <;> simp [a, b]
    rw [he]
    exact h.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp hb)
  obtain ⟨c, hc, hcuts⟩ := orderedEndpoints n hab
  let v : I × ℕ → L := fun p => y p.1 p.2
  let d : I × ℕ → Bool := fun p => c (.inr p)
  let w : B ⊕ (I × ℕ) → I × ℕ := Sum.elim (fun p => (p.val, 0)) (endpoint d)
  have hw : ∀ j, (if c j then b j else a j) = v (w j) := by
    rintro (j | j)
    · have hn := hc.ne_zero (.inl j)
      by_cases hj : c (.inl j) = true
      · simp [b, hj] at hn
      · simp [w, v, a, hj]
    · by_cases hj : c (.inr j) = true <;> simp [w, v, a, b, d, endpoint, hj]
  have hw' : AlgebraicIndependent K (v ∘ w) := by
    rwa [show (v ∘ w) = (fun j => if c j then b j else a j) from
      funext fun j => (hw j).symm]
  obtain ⟨exc, hB, hit⟩ := protectedVertices B d (Function.Injective.of_comp hw'.injective)
  let P := {p : I × ℕ // exc p.1 ≠ some p.2}
  have cover : ∀ p : P, ∃ j, w j = p.val := fun p => hit _ p.property
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice cover
  have hf' : Function.Injective f := fun p q hpq =>
    Subtype.ext ((hf p).symm.trans ((congrArg w hpq).trans (hf q)))
  refine ⟨exc, hB, ?_, ?_⟩
  · have he : (v ∘ w) ∘ f = fun p : P => y p.val.1 p.val.2 :=
      funext fun p => congrArg v (hf p)
    rw [← he]
    exact hw'.comp f hf'
  · intro N
    let s : Set (B ⊕ (I × ℕ)) := Sum.inr '' {p | m p < N}
    have hs : ∀ j ∈ s, n j < N := by
      rintro _ ⟨j, hj, rfl⟩
      exact hj
    have hu := hcuts N s hs
    have him : (fun i => a i - b i) '' s =
        (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) '' {p | m p < N} := by
      simp only [s, image_image, a, b, Sum.elim_inr]
    rw [him] at hu
    have hnum : ∀ j, m ((w j).1, (w j).2 - 1) ≤ n j := by
      rintro (j | ⟨i, t⟩)
      · exact le_rfl
      · by_cases hj : d (i, t) = true
        · simp [w, n, endpoint, hj]
        · simpa [w, n, endpoint, hj] using hm i t
    let Q := {p : I × ℕ // exc p.1 ≠ some p.2 ∧ N ≤ m (p.1, p.2 - 1)}
    let g : Q → P := fun p => ⟨p.val, p.property.1⟩
    have hg : Function.Injective g :=
      fun _ _ e => Subtype.ext (congrArg (fun p : P => p.val) e)
    let u : Q → {j // N ≤ n j} := fun p => ⟨f (g p), by
      have hl := hnum (f (g p))
      rw [hf] at hl
      exact p.property.2.trans hl⟩
    have hu' : Function.Injective u :=
      fun _ _ he => hg (hf' (congrArg Subtype.val he))
    have he : (fun j : {j // N ≤ n j} => if c j then b j else a j) ∘ u =
        fun p : Q => y p.val.1 p.val.2 :=
      funext fun p => (hw _).trans (congrArg v (hf (g p)))
    rw [← he]
    exact hu.comp u hu'

/-- The protected version at a single coefficient field. -/
theorem chooseProtected (y : I → ℕ → L) (B : Set I)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)))
    (hb : AlgebraicIndependent (IntermediateField.adjoin K
        (range (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))))
      (fun b : B => y b.val 0)) :
    ∃ exc : I → Option ℕ, (∀ i ∈ B, exc i = none) ∧
      AlgebraicIndependent K (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) := by
  obtain ⟨exc, hB, hi, _⟩ := chooseOrderedProtected y B (fun _ => 0) (fun _ _ => le_rfl) h hb
  exact ⟨exc, hB, hi⟩

end TailProof

module

public import Mathlib

/-!
# Simultaneous choice of endpoints

An independent family of differences admits an independent choice of one
endpoint per edge. The endpoints are labelled, even when values coincide.
For a ray, an injective choice leaves at most one vertex uncovered.
-/

@[expose] public noncomputable section

open Set

namespace TailProof

variable {I K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Replacing one coordinate by a transcendental element over the other coordinates. -/
theorem replaceIndependent [DecidableEq I] {z : I → L}
    (h : AlgebraicIndependent K z) (i : I) {v : L}
    (hv : Transcendental (Algebra.adjoin K (z '' {i}ᶜ)) v) :
    AlgebraicIndependent K (Function.update z i v) := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i] at h ⊢
  have he : EqOn (Function.update z i v) z {i}ᶜ :=
    fun _ hj => Function.update_of_ne hj _ _
  refine ⟨?_, ?_⟩
  · have e : (fun j : {j // j ≠ i} => Function.update z i v j.val) =
        (fun j : {j // j ≠ i} => z j.val) := funext fun j => he j.property
    rw [e]
    exact h.1
  · rw [he.image_eq, Function.update_self]
    exact hv

/-- A finite collection of differences may be replaced all at once,
leaving the remaining differences unchanged. -/
theorem finiteEndpoints {a b : I → L}
    (h : AlgebraicIndependent K (fun i => a i - b i)) (s : Finset I) :
    ∃ (z : I → L) (c : I → Bool), AlgebraicIndependent K z ∧
      (∀ i ∈ s, z i = if c i then b i else a i) ∧
      (∀ i ∉ s, z i = a i - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, fun _ => false, h, by simp, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨z, c, hz, hc, hr⟩ := ih
    have ht := ((AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hz).2
    rw [hr i hi] at ht
    have hv : ∃ d : Bool, Transcendental (Algebra.adjoin K (z '' {i}ᶜ))
        (if d then b i else a i) := by
      by_cases ha : IsAlgebraic (Algebra.adjoin K (z '' {i}ᶜ)) (a i)
      · exact ⟨true, fun hb => ht (ha.sub hb)⟩
      · exact ⟨false, ha⟩
    obtain ⟨d, hd⟩ := hv
    refine ⟨_, Function.update c i d, replaceIndependent hz i hd, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj₀
      · simp
      · have hji : j ≠ i := by exact fun hji => hi (hji ▸ hj₀)
        simp only [Function.update_of_ne hji, hc j hj₀]
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1, hr j hj.2]

/-- Compactness on binary choices, with a closed test for every finite set of labels. -/
theorem independentEndpoints {a b : I → L}
    (h : AlgebraicIndependent K (fun i => a i - b i)) :
    ∃ c : I → Bool, AlgebraicIndependent K (fun i => if c i then b i else a i) := by
  classical
  let T : Finset I → Set (I → Bool) := fun s =>
    {c | AlgebraicIndependent K (fun i : s => if c i then b i else a i)}
  have hclosed : ∀ s, IsClosed (T s) := by
    intro s
    let U : Set (s → Bool) :=
      {c | AlgebraicIndependent K (fun i : s => if c i then b i else a i)}
    exact (Set.toFinite U).isClosed.preimage
      (show Continuous (fun (c : I → Bool) (i : s) => c i) from
        continuous_pi fun i => continuous_apply i.val)
  have hfin : ∀ S : Finset (Finset I), (⋂ s ∈ S, T s).Nonempty := by
    intro S
    obtain ⟨z, c, hz, hc, _⟩ := finiteEndpoints h (S.biUnion id)
    refine ⟨c, mem_iInter₂.mpr ?_⟩
    intro s hs
    have he : (fun i : s => if c i then b i else a i) = z ∘ Subtype.val :=
      funext fun i => (hc i (Finset.mem_biUnion.mpr ⟨s, hs, i.property⟩)).symm
    change AlgebraicIndependent K (fun i : s => if c i then b i else a i)
    rw [he]
    exact hz.comp _ Subtype.val_injective
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfin
  refine ⟨c, algebraicIndependent_of_finite_type fun s hs => ?_⟩
  have hcs : AlgebraicIndepOn K (fun i => if c i then b i else a i) ↑hs.toFinset :=
    mem_iInter.mp hc hs.toFinset
  rwa [hs.coe_toFinset] at hcs

/-- The endpoint of a labelled edge in a disjoint union of rays. -/
def endpoint (c : I × ℕ → Bool) (p : I × ℕ) : I × ℕ :=
  (p.1, if c p then p.2 + 1 else p.2)

/-- Missing a vertex forces every later edge of that ray to point to the right. -/
theorem coversLater {c : I × ℕ → Bool} (h : Function.Injective (endpoint c))
    {i : I} {t : ℕ} (ht : (i, t) ∉ range (endpoint c)) :
    ∀ u > t, (i, u) ∈ range (endpoint c) := by
  have right : ∀ n ≥ t, c (i, n) = true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      by_contra hc
      exact ht ⟨(i, t), by simp [endpoint, hc]⟩
    | succ n _ ih =>
      by_contra hc
      have he := h (show endpoint c (i, n) = endpoint c (i, n + 1) by simp [endpoint, ih, hc])
      simp at he
  rintro (_ | u) hu
  · omega
  · exact ⟨(i, u), by simp [endpoint, right u (by omega)]⟩

/-- Record the *actual* uncovered times. A fully covered row is encoded by `none`. -/
theorem omittedTimes {c : I × ℕ → Bool} (h : Function.Injective (endpoint c)) :
    ∃ exc : I → Option ℕ, ∀ i t, exc i ≠ some t ↔ (i, t) ∈ range (endpoint c) := by
  classical
  suffices ∀ i, ∃ e : Option ℕ, ∀ t, e ≠ some t ↔ (i, t) ∈ range (endpoint c) by
    exact Classical.axiomOfChoice this
  intro i
  by_cases hx : ∃ t, (i, t) ∉ range (endpoint c)
  · obtain ⟨t, ht⟩ := hx
    refine ⟨some t, fun u => ?_⟩
    rcases lt_trichotomy u t with hu | rfl | hu
    · have hm : (i, u) ∈ range (endpoint c) := by
        by_contra hn
        exact ht (coversLater h hn t hu)
      simp [hm, hu.ne']
    · simp [ht]
    · simp [coversLater h ht u hu, hu.ne]
  · push Not at hx
    exact ⟨none, fun t => by simp [hx t]⟩

/-- An arbitrary family of rays, with one simultaneous choice of at most one
omission per row. No cardinality assumption is made on the row set. -/
theorem choose (y : I → ℕ → L)
    (h : AlgebraicIndependent K (fun p : I × ℕ => y p.1 p.2 - y p.1 (p.2 + 1))) :
    ∃ exc : I → Option ℕ, AlgebraicIndependent K
      (fun p : {p : I × ℕ // exc p.1 ≠ some p.2} => y p.val.1 p.val.2) := by
  obtain ⟨c, hc⟩ := independentEndpoints h
  let v : I × ℕ → L := fun p => y p.1 p.2
  have hv : AlgebraicIndependent K (v ∘ endpoint c) := by
    simpa only [v, Function.comp_def, endpoint, apply_ite, ite_self] using hc
  obtain ⟨exc, he⟩ := omittedTimes (Function.Injective.of_comp hv.injective)
  let R := {p : I × ℕ // exc p.1 ≠ some p.2}
  have hit : ∀ p : R, ∃ j, endpoint c j = p.val := fun p => (he _ _).mp p.property
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hit
  have hf' : Function.Injective f := fun p q hpq =>
    Subtype.ext ((hf p).symm.trans ((congrArg (endpoint c) hpq).trans (hf q)))
  refine ⟨exc, ?_⟩
  have heq : (v ∘ endpoint c) ∘ f = fun p : R => y p.val.1 p.val.2 :=
    funext fun p => congrArg v (hf p)
  rw [← heq]
  exact hv.comp f hf'

end TailProof

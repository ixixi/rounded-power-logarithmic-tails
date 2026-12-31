module

public import TailProof.Deficit.Total
public import TailProof.Deficit.Stabilization
public import TailProof.Optimal.Exact

/-! Summing over common times with an optimal choice of omissions. -/

@[expose] public noncomputable section

open Set IntermediateField OrbitProof

namespace TailProof

/-- Representative products in a specified finite set of rows. -/
def representatives (R : Finset J) : R → ℂ := fun d => M d.val.val

def representativeField (R : Finset J) := adjoin k (range (representatives R))

theorem representativeField_le (R : Finset J) : representativeField R ≤ K0 :=
  adjoin.mono k _ _ (fun _ ⟨d, hd⟩ => ⟨d.val, hd⟩)

/-- Joining the row products with the remaining logarithms. -/
theorem timeSlice_of_adjoin {F : Type} [Field F] [Algebra F ℂ]
    {R : Finset J} {exc : R → Option ℕ} {t : ℕ}
    (hm : AlgebraicIndependent F (representatives R))
    (hy : AlgebraicIndependent (adjoin F (range (representatives R)))
      (fun d : {d : R // exc d ≠ some t} => (Y d.val.val t : ℂ))) :
    AlgebraicIndependent F (timeSlice R exc t) := by
  have hi := hm.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp hy)
  apply (algebraicIndependent_equiv (Equiv.sumComm {d : R // exc d ≠ some t} R)).mp
  have he : timeSlice R exc t ∘ (Equiv.sumComm {d : R // exc d ≠ some t} R) =
      Sum.elim (fun d : {d : R // exc d ≠ some t} => (Y d.val.val t : ℂ))
        (representatives R) := by
    funext d
    cases d <;> rfl
  rwa [he]

/-- Any coefficient field from the representative field up to the orbit
field gives a bound in terms of the rank over all row differences. -/
theorem deficitOver (R : Finset J) (K : IntermediateField k ℂ)
    (hk : representativeField R ≤ K) (hK : K ≤ orbitField) (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit k R t ≤
      R.card - headRank K (fun i : R => fun r => (Y i.val r : ℂ)) := by
  let y := fun i : R => fun r => (Y i.val r : ℂ)
  have hd : AlgebraicIndependent K
      (fun p : R × ℕ => y p.1 p.2 - y p.1 (p.2 + 1)) := by
    apply independentOverSubfield hK
    exact differences_over_orbit.comp (fun p : R × ℕ => (p.1.val, p.2))
      (fun _ _ e => Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  obtain ⟨exc, h, he⟩ := optimalOmissions y hd
  have hi (t : ℕ) : AlgebraicIndependent k (timeSlice R exc t) := by
    apply timeSlice_of_adjoin (productAI.comp (Subtype.val : R → J) Subtype.val_injective)
    let f : {d : R // exc d ≠ some t} → {p : R × ℕ // exc p.1 ≠ some p.2} :=
      fun d => ⟨(d.val, t), d.property⟩
    exact independentOverSubfield hk (h.comp f fun _ _ h =>
      Subtype.ext (congrArg (fun p => p.val.1) h))
  have hb := totalDeficit_of_slices (fun _ => k) hi T
  rwa [he, Fintype.card_coe] at hb

/-- The bound for the smallest of these fields. -/
theorem sharpDeficit (R : Finset J) (T : Finset ℕ) :
    ∑ t ∈ T, timeDeficit k R t ≤
      R.card - headRank (representativeField R) (fun i : R => fun r => (Y i.val r : ℂ)) :=
  deficitOver R _ le_rfl ((representativeField_le R).trans K0_le_orbitField) T

/-- Enlarging the coefficient field cannot increase the rank of the heads
over the row differences. Thus the smallest admissible field gives the
strongest upper bound. -/
theorem headRank_antitone {I F L : Type} [Fintype I] [Field F] [Field L] [Algebra F L]
    {A B : IntermediateField F L} (h : A ≤ B) (y : I → ℕ → L) :
    headRank B y ≤ headRank A y := by
  classical
  obtain ⟨S, hs, hc⟩ := headBasis B y
  have he : (differenceField A y).restrictScalars F ≤
      (differenceField B y).restrictScalars F := by
    unfold differenceField
    rw [restrictScalars_adjoin_eq_sup, restrictScalars_adjoin_eq_sup]
    exact sup_le_sup h le_rfl
  have hi : AlgebraicIndependent (differenceField A y) (fun i : S => y i.val 0) :=
    independentOverSubfield he hs
  rw [← hc, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact card_le_trdegAdjoin (differenceField A y) (fun i => y i 0) hi
    (fun _ ⟨i, heq⟩ => ⟨i.val, heq⟩)

end TailProof

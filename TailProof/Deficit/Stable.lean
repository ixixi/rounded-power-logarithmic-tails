module

public import TailProof.Deficit.Split
public import TailProof.Deficit.Triangular
public import TailProof.Coefficients.Final
public import TailProof.Optimal.Rank

/-! A single stabilization threshold for every finite set of row labels. -/

@[expose] public noncomputable section

open Set Filter IntermediateField OrbitProof

namespace TailProof

/-- Vertices strictly after the last translate of a head. -/
def lateAt {R : Finset J} (N : ℕ) (S : Finset (R × ℕ)) :=
  S.filter (fun p => 5 * N ≤ p.1.val.val * 5 ^ p.2)

/-- Row labels occurring among the remaining vertices. -/
def earlyRows {R : Finset J} (N : ℕ) (S : Finset (R × ℕ)) : Set R :=
  Prod.fst '' ((S : Set (R × ℕ)) \ (lateAt N S : Set (R × ℕ)))

/-- The rank of the initial values over the final field of coefficients.
The latter is kept fixed when taking a subset of the rows. -/
def finalHeadRank (R : Finset J) (C : IntermediateField k ℂ) (A : Set R) : Cardinal :=
  let U := C ⊔ adjoin k (algLogs : Set ℂ)
  Algebra.trdeg U (adjoin U ((fun d : R => (Y d.val 0 : ℂ)) '' A))

theorem earlierDifference {R : Finset J} (C : IntermediateField k ℂ)
    {N : ℕ} (p : R × ℕ) (h : p.1.val.val * 5 ^ p.2 < N) :
    rowLogs R p - rowLogs R (p.1, p.2 + 1) ∈ C ⊔ logField R N := by
  have he := congrFun (rowFactor_eq_diff R) p
  exact (le_sup_right : logField R N ≤ C ⊔ logField R N)
    (he ▸ logFactor_mem_logField R (rowFactor (R := R) p) h)

/-- A vertex before `5 * N` differs from its initial value by a scalar. -/
theorem earlyTranslate {R : Finset J} (C : IntermediateField k ℂ)
    {N : ℕ} (p : R × ℕ) (h : p.1.val.val * 5 ^ p.2 < 5 * N) :
    rowLogs R p - (Y p.1.val 0 : ℂ) ∈ C ⊔ logField R N := by
  obtain ⟨i, r⟩ := p
  change i.val.val * 5 ^ r < 5 * N at h
  induction r with
  | zero => simp [rowLogs]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc] at h
    have he : i.val.val * 5 ^ r < N := by omega
    simpa only [sub_sub_sub_cancel_left] using
      (C ⊔ logField R N).sub_mem (ih (by omega)) (earlierDifference C (N := N) (R := R) (i,r) he)

/-- Every active edge gives a right endpoint. This equivalence uses the
strict lower bound on the threshold to rule out time zero. -/
theorem lateAt_right {R : Finset J} (N : ℕ) (hn : ∀ i : R, i.val.val < N)
    (S : Finset (R × ℕ)) (q : R × ℕ) (hq : q ∈ lateAt N S) :
    ∃ p ∈ {p : R × ℕ | N ≤ p.1.val.val * 5 ^ p.2}, q = (p.1, p.2 + 1) := by
  obtain ⟨i, r⟩ := q
  have he : 5 * N ≤ i.val.val * 5 ^ r := (Finset.mem_filter.mp hq).2
  cases r with
  | zero =>
    simp only [pow_zero, mul_one] at he
    have := hn i
    omega
  | succ r =>
    refine ⟨(i,r), ?_, rfl⟩
    change N ≤ i.val.val * 5 ^ r
    rw [pow_succ, ← mul_assoc] at he
    omega

/-- Stabilization holds simultaneously for all finite subsets of the
infinite array. No omission or choice of endpoints occurs here. -/
theorem stableRank (R : Finset J) (C : IntermediateField k ℂ)
    (hC : C ≤ orbitField) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset (R × ℕ),
      Algebra.trdeg ↥(C ⊔ logField R N)
        (adjoin ↥(C ⊔ logField R N) (rowLogs R '' (S : Set (R × ℕ)))) =
      ((lateAt N S).card : Cardinal) + finalHeadRank R C (earlyRows N S) := by
  let H := fun n => C ⊔ logField R n
  let U := C ⊔ adjoin k (algLogs : Set ℂ)
  let x := fun d : R => (Y d.val 0 : ℂ)
  let z := fun p : R × ℕ => rowLogs R p - rowLogs R (p.1, p.2 + 1)
  have hm : Monotone H := fun _ _ h => sup_le_sup le_rfl (logField_mono R h)
  have hu : (⨆ n, H n) = U := by
    simp only [H, U, iSup_sup_eq, iSup_const, iSup_logField]
  have he : ∀ᶠ n in atTop, labelled (H n) x = labelled U x := by
    rw [← hu]
    exact eventually_labelled_eq x H hm
  have hh : ∀ᶠ n in atTop, ∀ i : R, i.val.val < n :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  apply eventually_atTop.mp
  filter_upwards [he, hh] with N hN hn
  have hle (n : ℕ) : H n ≤ U := (le_iSup H n).trans_eq hu
  let A := {p : R × ℕ | N ≤ p.1.val.val * 5 ^ p.2}
  have hz : AlgebraicIndepOn (H N) z A := late_differences R N C hC
  have hzu (p : A) : z p.val ∈ U :=
    hle _ (earlierDifference C (R := R) p.val (Nat.lt_succ_self _))
  let W := adjoin (H N) (range x)
  have hi : AlgebraicIndepOn W z A := independentOverHeads (hle N) hN hz hzu
  have h0 (i : R) : rowLogs R (i, 0) ∈ range (algebraMap W ℂ) :=
    ⟨⟨_, subset_adjoin (H N) (range x) (mem_range_self i)⟩, rfl⟩
  have hd (p : R × ℕ) (hp : p ∉ A) : z p ∈ range (algebraMap W ℂ) := by
    have hv : z p ∈ H N := earlierDifference C p (lt_of_not_ge hp)
    exact ⟨⟨_, W.algebraMap_mem (⟨z p, hv⟩ : H N)⟩, rfl⟩
  intro S
  have hl := independentRightVertices (rowLogs R) A h0 hd hi (lateAt N S)
    (lateAt_right N hn S)
  have ht : ∀ p ∈ S, p ∉ lateAt N S → rowLogs R p - x p.1 ∈ range (algebraMap (H N) ℂ) :=
    fun p hp h => ⟨⟨_, earlyTranslate C p
      (lt_of_not_ge fun hg => h (Finset.mem_filter.mpr ⟨hp,hg⟩))⟩, rfl⟩
  have hr := splitRank x (rowLogs R) S (lateAt N S) (Finset.filter_subset _ _) ht hl
  have hr' := congrArg (fun M : Matroid R => M.cRk (earlyRows N S)) hN
  simp only [labelledRank] at hr'
  exact hr.trans (congrArg ((↑(lateAt N S).card : Cardinal) + ·) hr')

end TailProof

module

public import Mathlib

/-! A simultaneous choice gives an exact set of omitted times on finitely many rows. -/

public section

namespace TailProof

/-- The union counts a repeated omission once. Rows with no omission contribute nothing. -/
theorem badTimesSubset {ι : Type} (exc : ι → Option ℕ)
    (rows : Finset ι) (good : ℕ → Prop)
    (survives : ∀ t, (∀ i ∈ rows, exc i ≠ some t) → good t) :
    ∃ bad : Finset ℕ, bad.card ≤ rows.card ∧
      (∀ t, t ∈ bad ↔ ∃ i ∈ rows, exc i = some t) ∧ ∀ t, t ∉ bad → good t := by
  let bad := rows.biUnion fun i => (exc i).toFinset
  have he (t : ℕ) : t ∈ bad ↔ ∃ i ∈ rows, exc i = some t := by
    simp only [bad, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]
  refine ⟨bad, ?_, he, fun t ht => survives t (fun i hi h => ht ((he t).mpr ⟨i, hi, h⟩))⟩
  have hc (i : ι) (_ : i ∈ rows) : (exc i).toFinset.card ≤ 1 := by
    cases exc i <;> simp
  simpa only [mul_one] using
    Finset.card_biUnion_le_card_mul rows (fun i => (exc i).toFinset) 1 hc

end TailProof

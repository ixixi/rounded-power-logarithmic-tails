module

public import TailProof.Products.ValueEstimate
public import TailProof.Products.Function

/-! Algebraic independence of the entire representative family. -/

public section

namespace TailProof

open Products

/-- The integer-coefficient argument proves algebraic independence
over the rationals before any change of scalars. -/
theorem productAI_finite {ι : Type} [Fintype ι] (d : ι → J)
    (hd : Function.Injective d) : AlgebraicIndependent ℚ (fun i => M (d i).val) := by
  classical
  by_contra h
  obtain ⟨D, V, hV, hv, hdim⟩ := rank_deficiency h
  let w (i : ι → Fin (D+1)) := weight d (boxExp i)
  let l := Finset.univ.sup w + 1
  have hw (i : ι → Fin (D+1)) : weight d (boxExp i) ≤ l :=
    (Finset.le_sup (f := w) (Finset.mem_univ i)).trans (Nat.le_succ _)
  obtain ⟨c, hc, hlim⟩ := auxiliary_limit d boxExp V hv hdim (Nat.succ_pos _ : 0 < l)
  exact norm_descent hd (boxExp_inj D) hw hc hlim

theorem productAI_rat : AlgebraicIndependent ℚ (fun d : J => M d.val) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  exact productAI_finite (fun d : t => d.val) Subtype.val_injective

/-- No hypotheses on logarithms or periods enter this theorem. -/
theorem productAI : AlgebraicIndependent k (fun d : J => (M d.val : ℂ)) := by
  exact (productAI_rat.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ)
    Complex.ofReal_injective).algebraicClosure

end TailProof

import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem fbar_eq_gt_intPt (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ)
    (l : ι) :
    ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z)
      ((genPt p (fun _ : ι => n) (ModP.Fbar p) l).coeff 0) = (z l : ModP.Fbar p) := by
  have hu : (genPt p (fun _ : ι => n) (ModP.Fbar p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : VarT (fun _ : ι => n)) := by
    simp only [genPt, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans
      (map_intCast (WittVector.constantCoeff (p := p) (R := ModP.Fbar p)) (z l))

theorem factPrime80 : FactPrimeMvPolynomialFinOne := by
  intro p _ n H F x y hn hxy
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  rw [map_pow, map_mul, inclOf, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    fbar_eq_gt_intPt p n hn, fbar_eq_gt_intPt p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (evalDefDefFact F x y 0 : ModP.Fbar p) * (evalDefDefFact F x y 1 : ModP.Fbar p) =
      ((x * y : ℤ) : ModP.Fbar p) := by
    simp [evalDefDefFact]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (ModP.Fbar p) p (x * y)).1 h0)

end ExplicitBounds2.RothTheorem2

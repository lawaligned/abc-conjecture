module
public import Arithmetic.CoreLib.JetTheory.InnerEqZeroOfExistsSet
import Arithmetic.CoreLib.JetTheory.Lemmas8
import Arithmetic.CoreLib.JetTheory.NrmCondProjTruncModComp
import Arithmetic.CoreLib.ModP.Indep

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace ImpImp4

private theorem struct_zMod_pow (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact NSAddOneEq2.struct_mul2 (S.eqvIs3 hγ hj) (S.eqvIs3 hγ mid) (S.eqvIs3 hγ hj').eqv (ih mid (by omega)) step

theorem struct_zMod_pow_mul2 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.struct_zMod_pow hγ hj hj' h).mul χ

theorem condProj_truncMod_comp_add (hγ : AdmissibleWtAndNot_mem p γ) (hj : j + 1 ≤ n) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) :
    condProj (truncMod p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have h6 : j ≤ n := j.le_succ.trans hj
  have hL : IsUniform (truncMod p (j + 1) ∘ E) := hE.comp (cardDiv_truncMod_zMod_pow hj)
  have low : truncMod p j ∘ truncMod p (j + 1) ∘ E = truncMod p j ∘ E := funext fun ω => truncMod_eq_truncMod j.le_succ hj _
  have upper := NSAddOneEq2.nrm_condProj_truncMod_comp (D := D) (fun _ => hγ.1) hL ((S.eqvIsEqvIsEqvIs γ (j + 1) hγ).eqv.dependsOnRV hL) (S.imp2 γ _ _ hγ hL)
  rw [low, ← (S.imp2 γ j _ hγ (hE.comp (cardDiv_truncMod_zMod_pow h6))).lawOn.2.1] at upper
  have lower := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and _).1 (zeroZero_abs_dependsOnRV_and _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.dependsOnRV_truncMod_comp hγ h6 hE)
  have sq := S.gram γ γ n _ _ E hγ hγ h6 h6 hE
  rw [min_self, inner__eq_nrm_pow2] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj h6 hE, min_eq_right j.le_succ, ← sq] at lower
  exact NSFintypeDecidableEq.eq201 upper lower

end ImpImp4
end CoreLib.JetTheory

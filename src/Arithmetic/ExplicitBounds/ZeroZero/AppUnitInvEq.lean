import Arithmetic.ExplicitBounds.ZeroZero.LamDefEq
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.ProjLine.TheoremImpStep
import Arithmetic.CoreLib.NSAbsFinEq.StepSmul
import Arithmetic.CoreLib.NSAbsFinEq.StructLamGeAbsExistsOne
import Arithmetic.CoreLib.ModP.InnerEqSubMulAverageAddMul
import Arithmetic.CoreLib.NSStruct.SumFinMulTheoremZero
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage
import Arithmetic.CoreLib.RFiltration.LawOnEqJointMap
import Arithmetic.CoreLib.RFiltration.AuxStepEqLe
import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.Lipschitz

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

private theorem average_eq_average5 {L : Type*} [ValLattice L] (u v : RFiltration L) : u.average2 ⊞₂ v.average2 = (u ⊞₂ v).average2 := by
  rw [RFiltration.average2, RFiltration.average2, RFiltration.average2, RFiltration.aux_eq_aux6, MetricCone.eq70, RFiltration.aux_eq_aux6,
    MetricCone.eq70, RFiltration.aux_eq_aux_add, RFiltration.average_eq_average_add_average, neg_add_rev]

private theorem sub_pow_add_mul_add_mul_add {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (h8 : 0 ≤ k) (δ0 : 0 ≤ δ) (h6 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have fn94 : v ≤ a + k * e := by nlinarith [mul_nonneg h8 e0, mul_le_mul_of_nonneg_left hcs h8]
  have h9 : k * e ≤ k := mul_le_of_le_one_right h8 e1
  have h10 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h11 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem mul_def_le_add {A : GlobalSystem} (d : DegreeFn A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.ZeroLtImp14 C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.RangeStepFinite x) (hxR : ProjLine.IntegralIn x R) (hT : A.Struct70 T)
    (hΛ : (A.pl q).fn269 Λ = 0) (hp : (A.pl q).fn269 p = 0) (tendstoAtTop : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (nrm x.average2 + δ))
    (h8 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * inner_ x.average2 x.average2 - δ * J * nrm x.average2 ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -NSGlobalSystemDegree.subLogMul d q Λ (x ⊞₂ (k : ℝ≥0) • RFiltration.indic T) ≤ X) (hY :
        NSGlobalSystemDegree.subLogMul d q Λ x ≤ Y) :
    k * NSGlobalSystemDegree.def3 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * inner_ (RFiltration.indic T).average2 x.average2 + (k : ℝ) ^ 2 / 2 + δ * (2 * nrm x.average2 + k)) := by
  rw [inner__eq_nrm_pow2] at h8
  set V := x ⊞₂ (k : ℝ≥0) • RFiltration.indic T
  have hIR : ProjLine.IntegralIn ((k : ℝ≥0) • RFiltration.indic T) R :=
    ((NSAbsFinEq.NSStep.integralIn_indic_one T).smul k).mono (by simpa using hk)
  have h9 := (NSGlobalSystemDegree.lipschitz2.aux14 A d q p hp).2 C x _ R hC hR hx ((GlobalSystem.RangeStepFinite.indic
      hT).smul _) hxR hIR
  rw [(NSGlobalSystemDegree.lipschitz2.aux14 A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at h9
  have hlip := (abs_le.1 ((NSGlobalSystemDegree.lipschitz2.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : NSGlobalSystemDegree.subLogMul d q p x = NSGlobalSystemDegree.subLogMul d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold NSGlobalSystemDegree.subLogMul; ring
  have e1 : nrm (RFiltration.indic T).average2 ≤ 1 := by
    simpa using NSStruct.nrm_average_le (NSAbsFinEq.NSStep.integralIn_indic_one (M := A.M) T)
  have h6 : nrm V.average2 ^ 2 = nrm x.average2 ^ 2 + (k : ℝ) ^ 2 * nrm (RFiltration.indic T).average2 ^ 2 +
      2 * ((k : ℝ) * inner_ (RFiltration.indic T).average2 x.average2) := by
    rw [← average_eq_average5, RFiltration.smul_average_eq_smul, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__eq_inner_ x.average2,
      NNReal.coe_natCast, mul_pow]
  have hcs : inner_ (RFiltration.indic T).average2 x.average2 ≤ nrm (RFiltration.indic T).average2 * nrm x.average2 :=
    (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _)
  have key := mul_le_mul_of_nonneg_left (sub_pow_add_mul_add_mul_add (zero_le_nrm _)
    (zero_le_nrm _) e1 (Nat.cast_nonneg k) hδ h6 hcs) tendstoAtTop
  have x2 := mul_le_mul_of_nonneg_left hdist (zero_le_nrm V.average2)
  linarith

private theorem eqEq_indic_eq_indic_appUnit {A : GlobalSystem} (g : RenamingGroup) (T : A.M.Sub Unit) :
    A.toFieldSystem.eqEq9 g (RFiltration.indic T) = RFiltration.indic (NSGlobalSystemDegree.appUnitDef A g T) := by
  refine RFiltration.ext (funext fun a => ?_)
  rw [A.toFieldSystem.eqEq_step_eq_app]
  simp only [RFiltration.indic_step_eq_le]
  split_ifs <;> simp [NSGlobalSystemDegree.appUnitDef]

private theorem eqEq_average_eq_eqEq {A : GlobalSystem} (g : RenamingGroup) (y : A.M.F) :
    A.toFieldSystem.eqEq9 g y.average2 = (A.toFieldSystem.eqEq9 g y).average2 := by
  change A.toFieldSystem.eqEq9 g (y.aux30 (-y.average)) =
    (A.toFieldSystem.eqEq9 g y).aux30 (-(A.toFieldSystem.eqEq9 g y).average)
  rw [A.toFieldSystem.eqEq_aux_eq_eqEq_aux, A.toFieldSystem.eqEq_average_eq_average]

private theorem appUnit_inv_eq {A : GlobalSystem} (g : RenamingGroup) (S : A.M.Sub Unit) :
    NSGlobalSystemDegree.appUnitDef A g (NSGlobalSystemDegree.appUnitDef A g⁻¹ S) = S := by
  simp only [NSGlobalSystemDegree.appUnitDef]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem subLog_le_mul {A : GlobalSystem} (d : DegreeFn A) {J c r3 eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : RenamingGroup} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.Struct70 S) (hK : A.Struct70 K)
    (hp : (A.pl q).fn269 p = 0) (tendstoAtTop : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (h8 : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → NSGlobalSystemDegree.def3 d q p T ≤ J * inner_ (RFiltration.indic T).average2 x.average2
        + r3)
    (hL : ∀ T, NSGlobalSystemDegree.def3 d q Λ T + J * inner_ (RFiltration.indic T).average2 x.average2 - eL ≤
        NSGlobalSystemDegree.def3 d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    NSGlobalSystemDegree.subLogMulRelInclDef A q S K ≤ J * c * ModularVal.rel S K - NSGlobalSystemDegree.def3 d q (g • Λ) S -
        NSGlobalSystemDegree.def3 d q Λ K + 4 + 2 * r3 +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : CoreLib.totalOf (A.M.Sub Unit) = 1 := A.mass
  have h9 := appUnit_inv_eq g S
  have hS' : A.Struct70 (NSGlobalSystemDegree.appUnitDef A g⁻¹ S) := hS.actOn g⁻¹
  have hsup := (NSGlobalSystemDegree.lipschitz2.globalSystem4 A d q p S K hS hK).2
  have h10 := (NSGlobalSystemDegree.lipschitz2.field115 A d q g p).2.1 _ hS'
  have h11 := (NSGlobalSystemDegree.lipschitz2.field115 A d q g Λ).2.1 _ hS'
  rw [h9] at h10 h11
  have hgp : (A.pl q).fn269 (g • p) = 0 := by rw [(A.smul_eq_smul_eq q g p).1]; exact hp
  have t2 := (abs_le.1 ((NSGlobalSystemDegree.lipschitz2.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : inner_ (RFiltration.indic T).average2 x.average2 = inner_ (RFiltration.indic T) x - val T * x.average := by
    rw [RFiltration.inner__average_eq_inner_ hm, RFiltration.indic_average_eq]
  have h14 : inner_ (RFiltration.indic (NSGlobalSystemDegree.appUnitDef A g⁻¹ S)).average2 x.average2 = inner_ (RFiltration.indic S) (g • x) - val S
      * x.average := by
    rw [← A.toFieldSystem.inner__eqEq_eq_inner_ g, eqEq_average_eq_eqEq, eqEq_average_eq_eqEq, eqEq_indic_eq_indic_appUnit, h9, RFiltration.inner__average_eq_inner_ hm, RFiltration.indic_average_eq,
      A.toFieldSystem.eqEq_average_eq_average]
    rfl
  have x2 := RFiltration.inner__indic_sub_inner_ (le_sup_right : K ≤ S ⊔ K) hSK
  have x3 := RFiltration.mul_sub_le_inner_ (inf_le_left : S ⊓ K ≤ S) h8
  have n1 := inner__sub_inner__le_nrm_mul_dist (RFiltration.indic S) x' x
  have x4 := inner__sub_inner__le_nrm_mul_dist (RFiltration.indic (S ⊓ K)) x x'
  have zeroDefGe := inner__sub_inner__le_nrm_mul_dist (RFiltration.indic S) x (g • x)
  have mulPowLe2 := CoreLib.ModP.NSAbsAverageAbs.nrm_indic_le_one hm S
  have mulPow2 := CoreLib.ModP.NSAbsAverageAbs.nrm_indic_le_one hm (S ⊓ K)
  have d1 : nrm (RFiltration.indic S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mulPowLe2
  have d2 : nrm (RFiltration.indic (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg mulPow2
  have d3 : nrm (RFiltration.indic S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mulPowLe2
  have h15 : val (S ⊔ K) * x.average + val (S ⊓ K) * x.average = val S * x.average + val K * x.average := by
    rw [← add_mul, ← add_mul, ModularVal.modular]
  have hB : inner_ (RFiltration.indic (S ⊔ K)).average2 x.average2 + inner_ (RFiltration.indic (S ⊓ K)).average2 x.average2 -
      inner_ (RFiltration.indic K).average2 x.average2 - inner_ (RFiltration.indic (NSGlobalSystemDegree.appUnitDef A g⁻¹ S)).average2 x.average2 ≤
      c * ModularVal.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h14, ModularVal.rel_eq_sub S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB tendstoAtTop, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (NSGlobalSystemDegree.appUnitDef A g⁻¹ S)]

end ExplicitBounds2.ZeroZero2

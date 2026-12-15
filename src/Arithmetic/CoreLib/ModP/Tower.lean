module

public import Arithmetic.CoreLib.ModP.UpperEndToNNRealDefToNNGe
import Arithmetic.CoreLib.ModP.Lemmas7
import Arithmetic.CoreLib.ModP.FieldEqToNNReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

private def tower2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {n : ℕ} {η l : ℝ}
    (T : Zero3 D n η l) (h : Struct39 p η l) : TowerConstants2 W n l η where
  G := T.G
  q := T.q
  f := T.f
  zeroEqZero E _ := T.zeroEqZero E
  eqvIs3 := T.eqvIs3
  le15 j hj := T.field126 j j le_rfl hj
  leIsUniformImp j hj E hE := by simpa using T.field121 j hj (-1) E hE
  le26 j hj E E' _ _ := T.le26 j hj E E'
  field126 := T.ofRV3
  leIsUniformImpNrmPow j hj E hE := ⟨(T.inner_OfRV j hj E hE).2, EqEq.pred55 T (by linarith [h.le20]) hj hE⟩
  field142 j hj α hα := by
    simpa only [EqEq.field_eq_toNNReal _ _ hα.1] using (T.field142 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  ltMemIcc j hj α hα := by
    simpa only [EqEq.field_eq_toNNReal _ _ hα.1] using (T.field142 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  one15 _ hj _ hα _ hE := EqEq.one15 T hj h hα hE
  ltEqvIs := T.ltEqvIs
  field141 := T.field141
  ltIsUniformImpNrmLe := T.ltIsUniformImpNrmLe
  eqvIs := T.eqvIs
  ltOfRV := T.ofRV2
  ltIsUniformImpNrmPow := T.ltIsUniformImpNrmPow
  ltIsUniformPairedImpPred j hj E₁ E₂ hE := (T.pred_pred_pred_pred j hj 1 le_rfl E₁ E₂ hE).2.2.2
  ltIsUniformPaired j hj _ _ _ _ hE hs := EqEq.IsUniformPairedImpEqGt.addMul_eq_addMul (y := OmegaImpZMod.mul (upperEndToNNRealDef η l) (T.G j)) (T.ltIsUniformPaired2 j hj) hE hs
  field163 _ hj _ hr _ _ hE := EqEq.field163 T hj hE h.le20 hr
  ltGeZeroOneLe j hj ρ hρ E hE := ⟨(T.field166 j hj ρ hρ).1.inPolar E hE, (T.field166 j hj ρ hρ).2 E hE⟩
  ltGeZero j hj ϱ x2 E E' hE := by
    have line : addMul E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [addMul, Int.cast_natCast]
    exact line ▸ T.ltGeZeroLeImp j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 x2) E E' hE
  field107 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := EqEq.field107 T hj hE hk hc h hα hα₁ s
  field109 _ hj _ _ s _ _ hk hc hE := EqEq.field109 T hj hE hk hc s

end CoreLib.ModP

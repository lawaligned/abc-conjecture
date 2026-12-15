module

public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
public import Arithmetic.CoreLib.ModP.InnerIndicFieldEq
import Arithmetic.CoreLib.ModP.SuccSuccFieldZeroEq
import Arithmetic.CoreLib.ModP.NrmZeroPowEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open VecImpCovec
structure Struct47 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : Struct62 K (GLfin p)
  X : VecImpCovec S.src.a
  X' : VecImpCovec S.tgt.a
  Pred33 : S.d.Pred10 X X'
  B : MeasureFinIsFiniteMeasureSuppIco X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.aux462 {S T : Struct62 K (GLfin p)} (E : Ext S T) {X : VecImpCovec S.src.a} {X' : VecImpCovec S.tgt.a}
    (h : S.d.Pred10 X X') : T.d.Pred10 (X.fn266 E.i) (X'.fn266 E.i') :=
  ⟨by rw [f, f, eq_unit6, eq_unit6, E.comm]; exact congrArg _ h.1,
   by rw [VecImpCovec.h, VecImpCovec.h, eq_unit7, eq_unit7, E.comm]; exact congrArg _ h.2⟩
namespace Struct47
variable (σ : Struct47 K p)
@[reducible] def push {T : Struct62 K (GLfin p)} (E : Ext σ.S T) : Struct47 K p :=
  ⟨T, σ.X.fn266 E.i, σ.X'.fn266 E.i', E.aux462 σ.Pred33, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def aux44 : Struct47 K p := ⟨σ.S.eq52 (fn119 p), σ.X.aux44, σ.X'.aux44, σ.Pred33.aux44, σ.B.aux44 σ.S.tgt.one⟩
structure Struct57 (Y : VecImpCovec σ.S.src.a) (γ : ImpGeZeroDivMeasurable (p := p)) : Prop where
  compat : ZeroAndZero σ.X Y
  Pred33 : σ.S.d.Pred10 Y (σ.B.field44 γ)
theorem struct_smul_const (l : ℝ≥0) : σ.Struct57 (l • σ.X) (.const l) :=
  ⟨by simpa only [VecImpCovec.one_ge_zero_smul] using σ.X.zeroAnd13.smul 1 l,
    (σ.Pred33.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.field_const_eqv_smul l).1.symm, (σ.B.field_const_eqv_smul l).2.symm⟩⟩
theorem Struct57.push {σ : Struct47 K p} {Y γ} (h : σ.Struct57 Y γ) {T} (E : Ext σ.S T) : (σ.push E).Struct57 (Y.fn266 E.i) γ :=
  ⟨(zeroAnd_iff_zeroAnd2 E.i).2 h.compat, by rw [MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field]; exact E.aux462 h.Pred33⟩
theorem Struct57.aux44 {σ : Struct47 K p} {Y γ} (h : σ.Struct57 Y γ) : σ.aux44.Struct57 Y.aux44 γ :=
  ⟨h.compat.aux44, by rw [MeasureFinIsFiniteMeasureSuppIco.aux_field_eq_field]; exact h.Pred33.aux44⟩
theorem pow_eq_integralMul {Y γ} (h : σ.Struct57 Y γ) (Φ : Imp2 Y 0) (hK : sub5 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.integralMulAdd σ.B.m :=
  NSMemIcoOne.pow_eq_integralMul Φ σ.S.src.one σ.S.tgt.one σ.Pred33 σ.B hK h.Pred33
theorem aux501 {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) (Φ : Imp2 (l • σ.X) 0) :
    let P := σ.B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime
    nrm (P.f 1) ^ 2 ≤ inner_ (σ.S.d.unit2 Φ.H₀) (P.f 1) ∧
      nrm (P.f 1) ^ 2 = (p + 1) ^ 2 * nrm ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine NSMemIcoOne.aux501 Φ σ.S.src.one σ.S.tgt.one σ.Pred33 σ.B ?_ hl (σ.struct_smul_const l).Pred33
  have h := Φ.aux25 2 le_rfl
  rw [sub5, f, VecImpCovec.h, smul_eq_smul12, smul_eq_smul19, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem aux439 {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) (Φ : Imp2 (l • σ.X) 0) :
    let γ : ImpGeZeroDivMeasurable (p := p) := .const l
    nrm Φ.zero5 ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.unit2 Φ.H₀ = σ.S.d.unit2 Φ.b ⊞₂ (σ.B.field44 γ.defFactPrime).f 1 ∧
      inner_ (σ.S.d.unit2 Φ.H₀) (σ.S.d.unit2 Φ.b) = inner_ Φ.H₀ Φ.b ∧
      σ.S.d.unit2 Φ.sig = σ.S.d.unit2 Φ.zero5 ⊞₂ σ.B.fn162 γ.defEqSmulAdd γ.smulAddOne 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.field44 δ).PredDefEqv i (σ.S.d.unit2 Φ.zero5) ∧ inner_ (σ.S.d.unit2 Φ.zero5) ((σ.B.field44 δ).f i) = 0 := by
  refine NSAndInner.aux439 Φ σ.S.src.one σ.S.tgt.one σ.Pred33 (fun i hi => ?_) (σ.struct_smul_const l).Pred33
    (σ.aux501 hl Φ).1 (σ.aux501 hl Φ).2
  have h := Φ.aux25 i hi
  rw [sub5, f, VecImpCovec.h, smul_eq_smul12, smul_eq_smul19, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end Struct47

end CoreLib.ModP

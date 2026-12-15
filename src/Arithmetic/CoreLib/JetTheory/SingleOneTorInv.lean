module

public import Arithmetic.CoreLib.JetTheory.ExistsAtToLpUnit
public import Arithmetic.CoreLib.JetTheory.FrobLimitZeroFbarEqZero
import Arithmetic.CoreLib.JetTheory.SingleOnePredOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
def singleOneTorInv (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (Fbar p)ˣ) : Ω.F :=
  eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D t)⁻¹ • X.ζ (field27 i a b s)
def ExistsAtEqFbar (i a b : ℕ) : Prop :=
  ExistsAtTopDiv p (ι := {q : (Fbar p)ˣ × (Fbar p)ˣ // (q.1 : Fbar p) + q.2 = 1})
    (fun D q => X.a (invFunEqSub a (basisVec b)) • X.singleOneTorInv i a b (-1) D q.1.1) fun D q => X.singleOneTorInv i a b 1 D q.1.2

theorem existsAt_single_one_field {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.ExistsAtToLpUnit (Finsupp.single a 1) (field27 0 a b s) := by
  obtain ⟨u, rfl⟩ := hs
  have one : X.ExistsAtToLpUnit (Finsupp.single a 1) (field27 0 a b 1) := ⟨1, .of_forall fun D _ => NSEqEqDilatransvection.singleOne_pred_one X h D⟩
  have one3 := one.map (eqEq_dilatransvectionMono u b _) (.inl (NSEqEqDilatransvection.field175 0 1))
  rwa [NSEqEqDilatransvection.eqEq_dilatransvectionMono_field_eq h, one_mul] at one3
theorem existsAt_zero {a b : ℕ} (h : a ≠ b) : X.ExistsAtEqFbar 0 a b :=
  ⟨6, .of_forall fun D q => NSEqEqDilatransvection.invFun_basisVec_smul_eqMap X h D q.2⟩
end ActSysActionStruct

end CoreLib.JetTheory

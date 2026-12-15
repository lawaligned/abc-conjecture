module

public import Arithmetic.CoreLib.Networks.EqEqRescaleByMulEq
public import Arithmetic.CoreLib.Networks.EqGtZeroElim
import Arithmetic.CoreLib.Networks.FintypeImpFilterOne

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

theorem nonempty_mulFintype {F : Flat} (hF : F.Pred35) {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : FinsetBitIdxFintype F r) (h0 : MoveFintypeImp r)
    {I I' : Finset BitIdx} (hd : Disjoint I I') : Nonempty (MulFintypeImp r I I') := by
  obtain ⟨F', hF', hm⟩ := pred_and_structPlane F hF
  exact NSAux5.ImpImp5.nonempty_mulFintype ⟨hm, hF, hF', h, h0⟩ hd

end CoreLib.Networks

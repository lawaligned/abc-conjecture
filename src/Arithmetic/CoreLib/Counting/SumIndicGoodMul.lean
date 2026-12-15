module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
import Arithmetic.CoreLib.Counting.BoolCubeIndicInrEqGt

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem sum_indic_good_mul {𝓛 : Struct67} {x : ℕ} (P : GoodBoolCubeImp 𝓛 x) (hψ : 𝓛.FinAddOneAbsEncode) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing)
    (w : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) → Term (𝓛.l + 1)) :
    ∑ κ, indic (P.good κ) * (P.impImp κ).val E w =
      P.linForm (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.fn237 (prodEqGtStructureImpSrc E) z * indic (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [GoodBoolCubeImp.linForm, fn215, @eq_gt_elim Val.fn283]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← ImpSrcImp.boolCube_indicInr_eq_gt (P.ok κ h) (ImpSrcImp.struct66 (P.ok κ h) hψ hb) E κ, indic_eq_one h, one_mul]
    simp only [Sum.elim_inl, indic_eq_one h, one_mul]
  · simp only [Sum.elim_inl, indic_eq_zero h, zero_mul, sum_const_zero]

end
end CoreLib.Counting

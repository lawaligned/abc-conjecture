module

public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef
import Arithmetic.CoreLib.ModP.ElimDivOneZeroMul
import Arithmetic.CoreLib.ModP.ElimDivMapEqElimDiv

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def sumMemRangeAddOne (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1), C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem sumMem_eq_aux (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : sumMemRangeAddOne γ D q = NSAux22.aux36 γ D q :=
  (NSAux22.linForm_eq_sum D q _ _).symm
theorem isCoprime_sumMem_maxNat_sumMem (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (sumMemRangeAddOne γ (maxNatDegreeDef f g) f) (sumMemRangeAddOne γ (maxNatDegreeDef f g) g) ∧
      mul5 a N b l (sumMemRangeAddOne γ (maxNatDegreeDef f g) f) (sumMemRangeAddOne γ (maxNatDegreeDef f g) g) = mul5 a N (fun v => γ • b v) l f g ∧
      ∀ s, elimDivCoeff (sumMemRangeAddOne γ (maxNatDegreeDef f g) f) (sumMemRangeAddOne γ (maxNatDegreeDef f g) g) s = elimDivCoeff f g (γ • s) := by
  simp only [sumMem_eq_aux]
  refine ⟨NSAux22.isCoprime_aux_maxNat_aux γ h, ?_, NSAux22.elimDiv_aux_maxNat_aux γ h⟩
  simp only [mul5, NSAux22.mulAdd_aux_maxNat_aux γ _ _ _ h, NSAux22.maxNat_aux_maxNat_aux γ h]
theorem isCoprime_one_zero_mul_add_one_mul (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      mul5 a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) =
        mul5 a N b l f g ∧
      ∀ s, elimDivCoeff (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • elimDivCoeff f g s := by
  refine ⟨NSAux22.isCoprime_one_zero_mul γ h, ?_, NSAux22.elimDiv_one_zero_mul γ h⟩
  simp only [mul5, NSAux22.mulAdd_smul_one_zero γ _ _ _ h, NSAux22.maxNat_one_zero_mul γ h]
omit [DecidableEq k] in
theorem mul_eq_gt_map {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    (f g : k[X]) : mul5 a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) = mul5 a N b l f g ∧
      ∀ s, elimDivCoeff (f.map φ) (g.map φ) (s.map φ) = (elimDivCoeff f g s).map φ := by
  refine ⟨?_, NSAux22.elimDiv_map_eq_elimDiv φ f g⟩
  simp only [mul5, NSAux22.mulAdd_map_eq_mulAdd, NSAux22.maxNat_map_eq_maxNat]
end CoreLib.ModP

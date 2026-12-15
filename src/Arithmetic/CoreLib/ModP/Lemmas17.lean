module

public import Arithmetic.CoreLib.ModP.ImpEndImp
public import Arithmetic.CoreLib.ModP.TheoremCarrierEqEqEqDefMul
public import Arithmetic.CoreLib.ModP.IsCoprimeAndZeroLe
import Arithmetic.CoreLib.ModP.OneEqMulGeZeroSmulTheoremCarrier

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : FinSystem.{0} K}

theorem SpecialLinearGroupFinImp.one_eq_mul_eq (S : SpecialLinearGroupFinImp M) {m : ℕ} (hS : S.toImpIdemMulEqNe.Pred23 m) {k : ℕ} (D D' : Data2 M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = ptMatrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.Pred ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.defMulAddField (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h6 : ∀ f' g', IsCoprime f' g' → mul5 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      mul5 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.eqGtTheoremPred.eq20 (s, 1) = ((mul5 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.defMulAddField (elimDivCoeff f g s) ⊞₂ D.eqGtTheoremPred.eq20 (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    NSAlg.injective10 hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := le_sum_mem_and n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @NSAlg.one_eq_mul_ge _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have field32 := mul_eq_mul_imp_mul_eq_gt hb hG h h' hd hfg
  by_cases elimEqGtInlInr : f * y = g * x
  · rw [field32.1 elimEqGtInlInr, split hfg elimEqGtInlInr s]
    congr 3
  ·
    obtain ⟨f', g', hc, h8⟩ := NSAlg.eq80 (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, NSAlg.prodMem_univ_eq_gt, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (NSAlg.prodSub_ne_zero b n) (NSAlg.prodSub_ne_zero b n) hd.symm
    have h9 := h6 f' g' hc
    rw [(mul_eq_mul_imp_mul_eq_gt hb hG h h' hd hc).1 h8] at h9
    have low := field32.2 elimEqGtInlInr
    obtain rfl : G = 0 := by omega
    rw [split hc h8 s, Int.toNat_eq_zero.2 (by omega)]
    simp
end CoreLib.ModP

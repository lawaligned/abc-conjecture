module

public import Arithmetic.CoreLib.ModP.StabIffMemOneComap
public import Arithmetic.CoreLib.ModP.MemOneComapOneStep
public import Arithmetic.CoreLib.ModP.PredEqGtElimZero
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSAlg
open ProjLine MetricCone
variable {K : Type} [Field K] [IsAlgClosed K] {M : FinSystem.{0} K} {m k : ℕ} {S : SpecialLinearGroupFinImp M} (hS : S.toImpIdemMulEqNe.Pred23 m)
  {D D' : Data2 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = ptMatrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.Pred ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.defMulAddField (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : Pred10 b (fun v => elimZeroSub (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, Eq15 (s : OnePoint K) ((g * (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β)) i j))
include hS hg hg' hy hz hc h₀

theorem mem56 {c : ℤ} {x : M.W} (hx : x ∈ oneComapEqGt ((D.eqGtTheoremPred.eq20 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ oneComapEqGt ((D'.eqGtTheoremPred.eq20 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := eq103 S hS
  obtain ⟨w, hw, fn94⟩ := aux228 hg hx
  have hv' := R.specialLinearGroupFinRatFunc s _ g₀ h₀ _ _ (existsMem_baseChange_ratFunc (R.π i) fn94)
  have hw' := R.mul_invZero_mul_oneZero (z' := fn225 D') hc (fun v a => hR ▸ pred_oneComap_oneComap S hS (hy v a))
    (fun v a j => hR ▸ stab_iff_mem_oneComap.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := mem_oneComap_one_step (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, fn225, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact one_mem_oneComap_mul_ge_zero_smul S (elimZeroSub (l v)) (n v) (hy v a) j hu

theorem mul_mul3 (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • theoremCarrierTheoremCarrierEq (S.ρ g₀) S.toImpIdemMulEqNe.eqEq14).step a ⊓ (D.eqGtTheoremPred.eq20 (s, 1)).step a' ≤
    (D'.eqGtTheoremPred.eq20 (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine le229 fun x ⟨hx, hx'⟩ => ?_
  rw [← theoremCarrier_smul_eq_smul, theoremCarrier_step_eq_step] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := mem_mapEnd_oneComap_iff_exists_mem_oneComap.1 hx
  have back : x₀ ∈ oneComapEqGt ((D.eqGtTheoremPred.eq20 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stab_iff_mem_oneComap.1 ((mapEnd_le_and_add D (S.ρ g₀⁻¹).1 fun v a => S.stab_one (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.integralIn13 hp).1]
  rw [← sum_mem_eq_one2 hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine oneComap_le_oneComap ((D'.eqGtTheoremPred.eq20 (s, 1)).anti ?_) (mem56 hS hg hg' hy hz hc h₀ back i)
    have := le_mul_add_one hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem one_eq_mul_ge_zero_smul_theoremCarrier : D'.eqGtTheoremPred.eq20 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • theoremCarrierTheoremCarrierEq (S.ρ g₀) S.toImpIdemMulEqNe.eqEq14 ⊞₂ D.eqGtTheoremPred.eq20 (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (RFiltration.eq259 (mul_mul3 hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.average_eq_sum_average hp, D.average_eq_sum_average hp, hz, RFiltration.average_eq_average_add_average, RFiltration.smul_average_eq_mul, S.theoremCarrier_eqEq_eq_defMul, defMul_average_eq_zero, mul_zero, zero_add]

omit hc h₀ in
theorem one_eq_mul_ge {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : NatDegreeLeAndNatDegreeLe n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : NatDegreeLeAndNatDegreeLe n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = prodMemElim n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (elimEqGtInlInr : f * y = f' * x) (s : K) :
    D'.eqGtTheoremPred.eq20 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.defMulAddField (elimDivCoeff f f' s) ⊞₂ D.eqGtTheoremPred.eq20 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := pred_eq_gt_elimZero (injective10 hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := eq_eq3 (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, elimEqGtInlInr]) s
  rw [one_eq_mul_ge_zero_smul_theoremCarrier hS hg hg' hy hz hc h₀, S.theoremCarrier_eqEq_eq_defMul, v₀, v₁]
  rfl

end CoreLib.ModP.NSAlg

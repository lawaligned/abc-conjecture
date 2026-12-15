module

public import Arithmetic.CoreLib.ModP.ImpGeZeroImpOmega
public import Arithmetic.CoreLib.ModP.AdmissibleWtComp
import Arithmetic.CoreLib.ModP.EqRestrictIco2
import Arithmetic.CoreLib.ModP.DimOfEqAppEq
import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense]

omit [W.IsDense] in
private theorem aux178 (D : ImpGeZeroImpOmega W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod p}
    (hE : IsUniform fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : Ren, ∀ γ, AdmissibleWt p γ → ∀ α, g • D.field118 γ (coordOf p (n α)) = D.field118 γ (E α) := by
  have names := isUniform_eq_gt_coordOf2 (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((isUniform_eq_gt_iff.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem ImpGeZeroImpOmega.power2 (D : ImpGeZeroImpOmega W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → Omega → ZMod p} {E' : (Σ α, Fin (q α)) → Omega → ZMod p} (hE : IsUniform fun ω α => E α ω)
    (h6 : IsUniform fun ω a => E' a ω) : ∃ (M₀ : FinSystem.{0} (Fbar p)) (φ ψ : M₀.toLatticeSystem.Hom W.M.toLatticeSystem)
      (hφ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := W.M) (φ.app Unit S) = FinSystem.dimOf S)
      (hψ : ∀ S : M₀.Sub Unit, FinSystem.dimOf (M := W.M) (ψ.app Unit S) = FinSystem.dimOf S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // AdmissibleWt p γ} → M₀.F), RFiltration.Struct48 x x' ∧ ∀ α γ,
        FinSystem.fn101 φ hφ (x (α, γ)) = D.field118 γ.1 (E α) ∧ FinSystem.fn101 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • bigSum Finset.univ fun l => D.field118 (γ.1 ∘ fn132 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := NSExistsVarPath.pred_of_exists σ
  obtain ⟨t, ht⟩ := NSExistsVarPath.pred_of_exists (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := NSExistsVarPath.dimOf_eq_app_eq2 hq hs ht D
  obtain ⟨g, hg⟩ := aux178 D hE hs.injective2
  obtain ⟨g', hg'⟩ := aux178 D h6 ht.injective2
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.fintypeSubDimOf g Unit _).trans (hφ S),
    fun S => (W.fintypeSubDimOf g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', smul_bigSum_eq_bigSum, hg' _ (NSExistsVarPath.admissibleWt_comp γ.2 pos)]
theorem eq_restrictIco3 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (fn132 p √2) = m) : m = restrictIcoOne p :=
  NSExistsVarPath.eq_restrictIco2 hp m h0 h1 h

private theorem isUniform_coordOf2 (n : ℕ) : IsUniform (coordOf p n) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_coordOf2 (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem isUniform_eq_gt5 : IsUniform fun ω (l : Fin 2) => coordOf p l ω :=
  isUniform_eq_gt_coordOf2 (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem nrm_bigSum_univ_fin (D : ImpGeZeroImpOmega W) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) :
    nrm (bigSum Finset.univ fun l : Fin 2 => D.field118 γ (coordOf p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat isUniform_eq_gt5
  have neImpImp : inner_ (D.field118 γ (coordOf p 0)) (D.field118 γ (coordOf p 1)) = 0 := by
    have := (D.B NSExistsVarPath.all).inner__eq_zero13 hγ hγ (NSExistsVarPath.linearIndependent_zMod3 zero_ne_one)
    rwa [D.link _ _ _ hγ (ne_zero12 _), D.link _ _ _ hγ (ne_zero12 _), e, e, linForm_single_one_eq, linForm_single_one_eq] at this
  have Pred41 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.bigSum_univ_eq zero_ne_one fun l => mem γ l hγ, Pred41, bigSum_empty_eq_zero, zero_eq, nrm_pow_eq_nrm_pow_add_nrm, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2,
    D.inner__eq hγ hγ (isUniform_coordOf2 _), D.inner__eq hγ hγ (isUniform_coordOf2 _)]
  exact (congrArg (_ + 2 * ·) neImpImp).trans (by ring)

private theorem integral_mul_eq_integral (D : ImpGeZeroImpOmega W) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (fn132 p √2 μ) * γ (fn132 p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.power2 (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coordOf p 0)
    (E' := fun a => coordOf p a.2) ((isUniform_coordOf2 0).comp (cardDiv (Equiv.funUnique Unit _).symm))
    (isUniform_eq_gt5.comp (cardDiv ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((nrm_eq_nrm16 φ hφ (x ((), ⟨γ, hγ⟩))).trans (nrm_eq_nrm16 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← inner__eq_nrm_pow2, D.inner__eq hγ hγ (isUniform_coordOf2 0), nrm_smul_eq_mul_nrm, mul_pow, nrm_bigSum_univ_fin D (NSExistsVarPath.admissibleWt_comp hγ (by positivity))] at e
  simpa using e

theorem ImpGeZeroImpOmega.eq_restrictIco (D : ImpGeZeroImpOmega W) (hp : 3 ≤ p) : D.m = restrictIcoOne p := by
  obtain ⟨fin, supp, mass⟩ := D.isFiniteMeasure_and_ico_one
  refine eq_restrictIco3 hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_mul_eq_integral D ((AdmissibleWt.const 1).indicator2 hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (NSExistsVarPath.measurable3 _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (NSExistsVarPath.measurable3 _ hA)]
  rfl

end CoreLib.ModP

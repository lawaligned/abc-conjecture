module
public import Arithmetic.CoreLib.JetTheory.WindowInd
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory.NSGeneralPosition
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n j j' : ℕ}

structure ImpGeZero (D : ImpGeZeroImpOmega W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, OmegaImpZMod W j
  le20 : 7 ≤ p
  field44 : AdmissibleWt p γ
  eq37 : ∀ k, fn2 D (δ k) (X k)
  lim : Tendsto (fun k => integralSubPow p γ (δ k)) atTop (𝓝 0)

variable {D : ImpGeZeroImpOmega W} {γ γ' : ℝ → ℝ≥0}

def ImpGeZero.Z (A : ImpGeZero D γ) (j : ℕ) : OmegaImpZMod W j := fun E => limUnder atTop fun k => A.X k j E

theorem aux159 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, Eq7 Ξ (x k) (y k)) : Eq7 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (zero_le_iInf _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := iInf_le_iInf_add_iInf Ξ a (x k) b
    rw [(h k).iInf_eq_iInf6] at h₁
    linarith [iInf_le_dist3 Ξ a (x k), iInf_le_dist3 Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [MetricCone Y] [Convexity Y] {a b : Y} {x y : ℕ → Y}
omit [Convexity Y] in
theorem tendsto_eq_gt_inner__inner_ (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => inner_ (x k) (y k)) atTop (𝓝 (inner_ a b)) := by
  have := ((MetricCone.continuous_eq_gt_inner__one (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendsto_eq_gt_atTop6 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((MetricCone.continuous_eq_gt_one (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem nonempty_impGe (hp : 7 ≤ p) (h : AdmissibleWtAndNot_mem p γ) : Nonempty (ImpGeZero D γ) := by
  choose δ X F lt using fun k : ℕ => and_integralSub_lt D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem dist_eq2 (hp : 7 ≤ p) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * integralSubPow p γ γ' := by
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, inner__eq2 hp hE h h hj, inner__eq2 hp hE h' h' hj, inner__eq2 hp hE h h' hj,
    integralSub_eq_integralMul_add h h', min_self]
  ring

namespace ImpGeZero
variable (A : ImpGeZero D γ) {E : Omega → ZMod (p ^ n)}

theorem tendsto_eq_gt_atTop7 (hj : j ≤ n) (hE : IsUniform E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← dist_eq2 (D := D) A.le20 hE A.field44 (A.eq37 _).field44 hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendsto_eq_gt_atTop2 {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendsto_eq_gt_atTop7 (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.eq37 a).dist_eq_dist10 A.le20 (A.eq37 b) le_rfl hE
  rw [eq378, eq378] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendsto_eq_gt_atTop8 (hj : j ≤ n) (hE : IsUniform E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendsto_eq_gt_atTop2 (NSAux15.isUniform_truncMod_comp hj hE)

theorem aux486 (hj : j ≤ n) (hE : IsUniform E) : Eq7 (bigSumRangeEq2 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  aux159 (A.tendsto_eq_gt_atTop8 hj hE) (A.tendsto_eq_gt_atTop7 hj hE) fun k => (A.eq37 k).imp2 A.le20 hj hE
theorem imp2 {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : Eq7 (bigSumRangeEq2 W j E) (A.Z j E) (fn244 D j (fun _ => γ) E) := by
  have := A.aux486 le_rfl hE
  rwa [eq378, low, NSGeneralPosition2.eq261 (γ' := fun _ => γ) fun i hi => by simp [ltZeroDefLowImpGe, hi]] at this

theorem eqMin (A' : ImpGeZero D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniform E) :
    inner_ ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * integralMulRestrictIco p γ γ' := by
  rw [← inner__eq2 (D := D) A.le20 hE A.field44 A'.field44 hj]
  refine tendsto_nhds_unique (tendsto_eq_gt_inner__inner_ (A.tendsto_eq_gt_atTop8 hj hE) (A'.tendsto_eq_gt_atTop8 hj' hE)) ?_
  simp only [fun k => (A.eq37 k).inner__eq A.le20 (A'.eq37 k) hj hj' hE]
  exact tendsto_eq_gt_inner__inner_ (A.tendsto_eq_gt_atTop7 hj hE) (A'.tendsto_eq_gt_atTop7 hj' hE)

theorem totalOf {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : inner_ (ofRV W E) (A.Z j E) = j * integralRestrictIcoDef p γ := by
  rw [← inner__ofRV_low_eq (D := D) A.le20 hE A.field44 le_rfl, ← eq378 (A.Z j)]
  refine tendsto_nhds_unique (tendsto_eq_gt_inner__inner_ tendsto_const_nhds (A.tendsto_eq_gt_atTop8 le_rfl hE)) ?_
  simp only [fun k => (A.eq37 k).totalOf A.le20 le_rfl hE]
  exact tendsto_eq_gt_inner__inner_ tendsto_const_nhds (A.tendsto_eq_gt_atTop7 le_rfl hE)

theorem trivObj {E : Omega → ZMod (p ^ 0)} (hE : IsUniform E) : A.Z 0 E = 0 := by
  have := A.eqMin A le_rfl le_rfl hE
  rw [eq378, inner__eq_nrm_pow2, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem eqvIsEqvIsEqvIs (j : ℕ) : EqvIsUniformImp (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendsto_eq_gt_atTop2 hE).const_smul g) ?_
    simp only [fun k => (A.eq37 k).eqv j g E hE]
    exact A.tendsto_eq_gt_atTop2 (hE.permute g)
  inPolar E hE := inPolar7 A.le20 hE (fun _ => A.field44) (A.imp2 hE)

omit [W.IsDense] in
theorem twistBy (β : (ZMod (p ^ j))ˣ) {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.eq37 k).unit j β E hE]

theorem fn210 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := isUniform_paired_iff_isUniform.1 hE
  refine tendsto_nhds_unique (tendsto_eq_gt_atTop6 (A.tendsto_eq_gt_atTop8 hj (isUniform_paired_iff_isUniform.1 (NSGeneralPosition2.isUniform_paired_eq_gt_add_mul hE _)).1)
    (A.tendsto_eq_gt_atTop8 hj' h₂)) ?_
  simp only [fun k => (A.eq37 k).sh n j j' i hj hj' hi E E' hE]
  exact tendsto_eq_gt_atTop6 (A.tendsto_eq_gt_atTop8 hj h₁) (A.tendsto_eq_gt_atTop8 hj' h₂)

theorem eq338 {X : ∀ j, OmegaImpZMod W j} (F : fn2 D γ X) {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : A.Z j E = X j E := by
  rw [← eq378 (A.Z j), ← eq378 (X j)]
  refine tendsto_nhds_unique (A.tendsto_eq_gt_atTop8 le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.eq37 k).dist_eq_dist10 A.le20 F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendsto_eq_gt_atTop7 le_rfl hE)

end ImpGeZero

end CoreLib.JetTheory.NSGeneralPosition

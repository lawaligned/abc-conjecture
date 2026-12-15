module

public import Arithmetic.CoreLib.ModP.NonemptyFinSystem
public import Arithmetic.CoreLib.ModP.IsUniformPairedEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSAbsEqEq NSAbsEqZero
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

section Sec74
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem AdmissibleWt.integrable7 (hγ : AdmissibleWt p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem AdmissibleWt.integral_sub_pow (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, AdmissibleWt p a → AdmissibleWt p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable7 hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end Sec74

namespace FinSystemZeroFbarMassTotalOf
variable {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
theorem zero_eq_zero {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.zModNeZeroImpSmul (AdmissibleWt.const 0) 0 hd
include hγ hγ'
theorem dist_pow_eq_integral_sub_pow {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_sub_pow B.ico_one_eq_zero2 hγ', dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, B.inner__eq3 hγ hγ hd, B.inner__eq3 hγ' hγ' hd,
    B.inner__eq3 hγ hγ' hd]
private theorem add_eq12 {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : IsFinCovec p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.add_eq15 hγ hγ' ne']
  refine (MetricCone.Struct39.eq520 (B.opposite2 hγ' hφ h₁) ?_ ?_).symm
  · rw [MetricCone.Struct39, B.inner__eq_zero13 hγ hγ' hd, B.inner__eq_zero17 hγ hγ' hφ ne h₀, add_zero]
  · rw [MetricCone.Struct39, B.inner__eq3 hγ hγ' ne', B.inner__eq_sub hγ hγ' hφ h₁, add_neg_cancel]
end FinSystemZeroFbarMassTotalOf

theorem NSAbsEqZero.linearIndependent_zMod_single_zero (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : Vec p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem FinSystemZeroFbarMassTotalOf.single_zero_one_add {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.aux36 hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p), Finsupp.single 1 1] := linearIndependent_zMod_single_one_vec_single zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : Vec p), Finsupp.single 1 1] := by
    simpa using linearIndependent_zMod_single_zero (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.ico_one_eq_zero2] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, IsFinCovec p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.eq323 hγ' (hγ.add hδ) split (by simp), B.add_eq12 hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.add_eq12 hγ hδ i₀ (fin 0) (by simp) (by simp), B.zeroAddOneEqZero hγ i₀]

namespace FinSystemVecNe
variable [W.IsDense] (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {g : fn85 p j}
def AndInner_ (g : fn85 p j) (y : O.T.N.F) : Prop :=
  ∀ i, MetricCone.Struct39 (O.G' (absEqGt g i)) (O.lowEqGt g i) y ∧ inner_ (O.G' (absEqGt g i)) y = 0
omit [W.IsDense] in
theorem smul_eq_smul30 (c : ℝ≥0) (u : W.M.F) : O.eq53 (c • u) = c • O.eq53 u := O.T.smul_eq_smul30 c u
include h hG
section closureAbsExistsTheoremModPSystem
variable {u u' : W.M.F} (hu : u ∈ closureAbsExistsTheoremModPSystem G g) (hu' : u' ∈ closureAbsExistsTheoremModPSystem G g)
include hu hu'
theorem eq527 : O.eq53 (u ⊞₂ u') = O.eq53 u ⊞₂ O.eq53 u' := (dist_unit_eq_dist3 h hG O.T hu hu').2.1
theorem inner__eq_inner_12 : inner_ (O.eq53 u) (O.eq53 u') = inner_ u u' := (dist_unit_eq_dist3 h hG O.T hu hu').2.2
theorem dist_eq_dist11 : dist (O.eq53 u) (O.eq53 u') = dist u u' := (dist_unit_eq_dist3 h hG O.T hu hu').1
theorem eq314 (e : O.eq53 u = O.eq53 u') : u = u' := by
  rw [← dist_eq_zero, ← O.dist_eq_dist11 h hG hu hu', e, dist_self]
end closureAbsExistsTheoremModPSystem

omit O in
theorem inner__add_one_add {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    inner_ (G.up (j + 1) L) (G.up (j + 1) L) = j * logRatio η := by
  rw [inner__eq_nrm_pow2, hG.nrm_pow_eq h (hL.comp (cardDiv_truncMod_zMod_pow j.le_succ))]
omit O in
theorem atTop_single_one_ge (g : fn85 p j) (i : ℕ) : AtTopAndInner_ G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (linFormEvensAbbrev (absEqGt g i))) :=
  have up := hG.bigSum_eq_gt_lt h j.le_succ
  atTop_single_linForm_absEq h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using inner__add_one_add h hG hL
omit O in
theorem atTop_single_ofRV_linForm (g : fn85 p j) (i : ℕ) : AtTopAndInner_ G g (Finsupp.single i (1 : ℝ≥0)) (ofRV W (linFormEvensAbbrev (absEqGt g i))) :=
  atTop_single_linForm_absEq h hG g i eqv_ofRV_omega_imp (by simpa using ofRV_omega_imp_ofRV) fun L hL => by
    simpa using (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1 L hL
theorem inner__absEq_eq_mul (g : fn85 p j) (i : ℕ) : inner_ (O.G' (absEqGt g i)) (O.G' (absEqGt g i)) = j * logRatio η := by
  rw [O.inner__eq_inner_12 h hG (atTop_single_one_ge h hG g i).mem61 (atTop_single_one_ge h hG g i).mem61, inner__add_one_add h hG (isUniform_linForm_absEq4 g i)]

theorem andInner (g : fn85 p j) {γ} (hγ : AdmissibleWt p γ) {d} (hd : d ≠ 0) : O.AndInner_ g (O.Z.F γ d) := fun i =>
  ⟨((O.pred_absEq_lowEq_and_of_opposite_absEq h hG g i).1.eq_pred_iff _).1 (O.pred_absEq_lowEq_and h hG hγ g i hd).1,
    ((O.isFin3 h hG (mapRange_absEq_ne_zero g i)).field44 hγ).1 d hd⟩
theorem zeroZero_abs_andInner (g : fn85 p j) : ZeroZero {y | O.AndInner_ g y} where
  zero i := ⟨struct_zero3 _ _, inner__zero_eq_zero3 _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [inner__smul_eq_mul_inner_2, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨MetricCone.Struct39.box (O.pred_absEq_lowEq_and_of_opposite_absEq h hG g i).1 (hx i).1 (hy i).1, by
    rw [MetricCone.Struct39.inner__eq_inner__add_inner_2 (O.pred_absEq_lowEq_and_of_opposite_absEq h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem aux360 {y y' : O.T.N.F} (hy : O.AndInner_ g y) (hy' : O.AndInner_ g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (absEqGt g 0) ⊞₂ b • O.G' (absEqGt g 1)
    let x' := a' • O.G' (absEqGt g 0) ⊞₂ b' • O.G' (absEqGt g 1)
    inner_ (x ⊞₂ y) (x' ⊞₂ y') = inner_ x x' + inner_ y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (dist_pow_eq_dist6 (zeroMem_abs_exists_ge _ _).zeroZero2 (O.zeroZero_abs_andInner h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨opposite2, off⟩ := O.pred_absEq_lowEq_and_of_opposite_absEq h hG g 1
  have aux25 := (opposite2.eq_pred_iff _).1 (off _ ((hG.bigSum_eq_gt_lt h j.le_succ).1.eqv.coordIdx_evens_pred_linForm g one_ne_zero)).1
  rw [inner__eq_inner_, MetricCone.Struct39.inner__add_inner__inner_ (smul_zero2 opposite2 b) ((MetricCone.Struct39.smul aux25 a).smul8 b) ((hy 1).1.smul8 b),
    inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq_inner_ y, inner__eq_inner_ y, (hy 0).2, (hy 1).2]
  simp
theorem inner__smul_absEq_zero {y y' : O.T.N.F} (hy : O.AndInner_ g y) (hy' : O.AndInner_ g y') (a a' : ℝ≥0) :
    inner_ (a • O.G' (absEqGt g 0) ⊞₂ y) (a' • O.G' (absEqGt g 0) ⊞₂ y') = a * a' * (j * logRatio η) + inner_ y y' ∧
    (a • O.G' (absEqGt g 0) ⊞₂ y) ⊞₂ (a' • O.G' (absEqGt g 0) ⊞₂ y') = (a + a') • O.G' (absEqGt g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [inner__smul_eq_inner_, O.inner__absEq_eq_mul h hG, smul_eq_add_smul5] using O.aux360 h hG hy hy' a 0 a' 0
theorem smul_absEq_zero_smul {y y' : O.T.N.F} (hy : O.AndInner_ g y) (hy' : O.AndInner_ g y') (a b : ℝ≥0) :
    (a • O.G' (absEqGt g 0) ⊞₂ y) ⊞₂ (b • O.G' (absEqGt g 1) ⊞₂ y') =
      (a • O.G' (absEqGt g 0) ⊞₂ b • O.G' (absEqGt g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.aux360 h hG hy hy' a 0 0 b).2
end FinSystemVecNe

end CoreLib.ModP

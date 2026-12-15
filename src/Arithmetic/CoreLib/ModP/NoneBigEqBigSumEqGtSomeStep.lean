module

public import Arithmetic.CoreLib.ModP.BigSumUnivEqGtOmit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] (D : ImpGeZeroImpOmega W)
namespace ImpGeZeroImpOmega
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, AdmissibleWt p (β α))
  {E : Option σ → Omega → ZMod p} (hE : IsUniform fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def noneBigSumEq (β : σ → ℝ → ℝ≥0) (E : Option σ → Omega → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  RFiltration.integralUnivIci (D.field118 γ (E none)) (D.bigSumUnivEqGtOmit β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem dependsOnRV3 : DependsOnRV (fun ω α => E (some α) ω) (D.bigSumUnivEqGtOmit β fun α => E (some α)) :=
  D.dependsOnRV_eq_gt_bigSum hβ (hE.aux2 (Option.some_injective σ))

omit [W.IsDense] in
theorem noneBig_eq_noneBig (hγ : AdmissibleWt p γ) {E' : Option σ → Omega → ZMod p} (h6 : IsUniform fun ω o => E' o ω) :
    D.noneBigSumEq β E a γ = D.noneBigSumEq β E' a γ := by
  obtain ⟨g, hg⟩ := hE.permute_eq5 h6
  rw [noneBigSumEq, ← integralUniv_smul_eq_integralUniv g, D.eqv γ hγ g _ (hE.one_one none), D.smul_bigSum_eq_bigSum_eq_gt_permute g hβ (hE.aux2 (Option.some_injective σ))]
  simp only [hg, noneBigSumEq]

private theorem rep_field_none_and (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : RFiltration.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.field118 γ (E none)) ∧ Φ.Rep f' (D.field118 γ' (E none)) ∧ Φ.Rep g (D.bigSumUnivEqGtOmit β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.aux349 hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), rep_eq_gt_sum_mem_bigSum _ fun α => rep (.inr α)⟩

theorem noneBig_smul_eq_pow (hγ : AdmissibleWt p γ) (c : ℝ≥0) : D.noneBigSumEq β E a (c • γ) = c ^ 2 * D.noneBigSumEq β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, h8, -, x2⟩ := D.rep_field_none_and hβ hE hγ hγ
  rw [noneBigSumEq, D.smul hγ (hE.one_one none), RFiltration.Flat.integralUniv_smul_eq_pow h8 x2, noneBigSumEq]

theorem aux391 (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') :
    |√(D.noneBigSumEq β E a γ) - √(D.noneBigSumEq β E a γ')| ≤ dist (D.field118 γ (E none)) (D.field118 γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, h8, x3, x2⟩ := D.rep_field_none_and hβ hE hγ hγ'
  exact RFiltration.Flat.aux170 h8 x3 x2 a

theorem noneBig_add_eq_noneBig (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.noneBigSumEq β E a (γ + γ') = D.noneBigSumEq β E a γ + D.noneBigSumEq β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, h8, x3, x2⟩ := D.rep_field_none_and hβ hE hγ hγ'
  have Pred41 := D.dependsOnRV3 hβ hE
  rw [noneBigSumEq, D.add hγ hγ' (hE.one_one none)]
  refine D.integralUniv_eq_integralUniv_add_integralUniv hγ (hE.one_one none) hE.1 (D.dependsOnRV_field hγ' hE none)
    (Pred41.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.inner__field_eq_zero3 hγ hE (fun α => Option.some_ne_none α) Pred41) h8 x3 x2 a
  simp only [D.inner__eq hγ hγ' (hE.one_one none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem noneBig_one_eq_bigSum : D.noneBigSumEq β E a 1 = val ((D.bigSumUnivEqGtOmit β fun α => E (some α)).step a) * Real.log p := by
  rw [noneBigSumEq, D.one _ (hE.one_one none),
    RFiltration.integralUniv_eq_step_mul (ofRV_step_eq_ofRV (hE.indep_eq_gt fun α => Option.some_ne_none α) (D.dependsOnRV3 hβ hE)),
    nrm_ofRV_pow_eq (hE.one_one none).1, (hE.one_one none).H, ZMod.card]

private abbrev absNoneEqGtAbs (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem noneBig_comp_sqrt_eq (hγ : AdmissibleWt p γ) : D.noneBigSumEq β E a (γ ∘ fn132 p √2) = D.noneBigSumEq β E a γ := by
  have hr : AdmissibleWt p (γ ∘ fn132 p √2) := hγ.fn132 (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', h6⟩ := zMod_isUniform_eq_gt p (Σ o, Fin (absNoneEqGtAbs σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power2 (absNoneEqGtAbs σ) (by rintro (_ | _) <;> simp) hE h6
  let i : Fin 2 → Option σ → Σ o, Fin (absNoneEqGtAbs σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have isUniform := fun l => h6.aux2 (hi l)
  set y := D.bigSumUnivEqGtOmit β fun α => E' ⟨some α, 0⟩ with hy
  have h9 : DependsOnRV (fun ω α => E' ⟨some α, 0⟩ ω) y := D.dependsOnRV3 hβ (isUniform 0)
  have transfer : D.noneBigSumEq β E a γ = RFiltration.integralUnivIci ((NNReal.sqrt 2)⁻¹ • bigSum Finset.univ fun l : Fin 2 =>
      D.field118 (γ ∘ fn132 p √2) (E' ⟨none, l⟩)) y a := by
    have left : FinSystem.fn101 φ hφ (bigSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.bigSumUnivEqGtOmit β fun α => E (some α) := by
      rw [bigSum_eq_bigSum_eq_gt2]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : FinSystem.fn101 ψ hψ (bigSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [bigSum_eq_bigSum_eq_gt2]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [bigSum] using D.field_comp_sqrt_eq (hβ α) (h6.one_one _) (q := 1) (n := 0) rfl
    rw [noneBigSumEq, ← (hx none ⟨γ, hγ⟩).1, ← left, integralUniv_eq_integralUniv, ← integralUniv_eq_integralUniv ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.aux349 h6 id (fun j => j.1.elim (γ ∘ fn132 p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := rep_eq_gt_sum_mem_bigSum _ fun α => rep ⟨some α, 0⟩
  have h10 : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.field118 (γ ∘ fn132 p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := h10 0
  have r₁ := h10 1
  have x4 := rep_eq_gt_sum_mem_bigSum Finset.univ h10
  have two : (bigSum Finset.univ fun l : Fin 2 => D.field118 (γ ∘ fn132 p √2) (E' ⟨none, l⟩)) =
      D.field118 (γ ∘ fn132 p √2) (E' ⟨none, 0⟩) ⊞₂ D.field118 (γ ∘ fn132 p √2) (E' ⟨none, 1⟩) :=
    RFiltration.Flat.eq301 (by simpa only [Fin.sum_univ_two] using x4) (Φ.add r₀ r₁)
  have neImpImp : inner_ (D.field118 (γ ∘ fn132 p √2) (E' ⟨none, 0⟩)) (D.field118 (γ ∘ fn132 p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.inner__field_eq_zero3 hr h6 (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).dependsOnRV (h6.one_one _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, RFiltration.Flat.integralUniv_smul_eq_pow (Φ.add r₀ r₁) ry, D.integralUniv_eq_integralUniv_add_integralUniv hr (h6.one_one _) h6.1 (D.dependsOnRV_field hr h6 _)
    (h9.mono fun _ _ e => funext fun α => congrFun e _) neImpImp (D.inner__field_eq_zero3 hr h6 (by simp) h9) r₀ r₁ ry]
  have e₀ := D.noneBig_eq_noneBig hβ hE a hr (isUniform 0)
  have e₁ := D.noneBig_eq_noneBig hβ hE a hr (isUniform 1)
  change _ = _ * (D.noneBigSumEq β (fun o => E' (i 0 o)) a _ + D.noneBigSumEq β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem nrm_field_indicator_one {I : Set ℝ} (hI : MeasurableSet I) :
    nrm (D.field118 (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have field44 : AdmissibleWt p (I.indicator 1) := (AdmissibleWt.const 1).indicator2 hI
  rw [← inner__eq_nrm_pow2, D.inner__eq field44 field44 (hE.one_one none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem noneBig_indicator_one_eq (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.noneBigSumEq β E a (I.indicator 1) = val ((D.bigSumUnivEqGtOmit β fun α => E (some α)).step a) * D.m.real I := by
  have := D.isFiniteMeasure4
  have field44 : ∀ {I : Set ℝ}, MeasurableSet I → AdmissibleWt p (I.indicator 1) := (AdmissibleWt.const 1).indicator2
  have le : ∀ I, MeasurableSet I → D.noneBigSumEq β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (RFiltration.integralUniv_le_nrm_pow _ _ _).trans_eq (D.nrm_field_indicator_one hE hI)
  obtain ⟨ν, _, hν⟩ := real_eq D.m (fun I => D.noneBigSumEq β E a (I.indicator 1))
    (fun _ _ => RFiltration.zero_le_integralUniv _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.noneBig_add_eq_noneBig hβ hE a (field44 hI) (field44 hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.noneBig_one_eq_bigSum hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.bigSumUnivEqGtOmit β fun α => E (some α)).step a) = s := ⟨⟨_, ValLattice.zero_le28 _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.ico_one_eq_zero2)) measureReal_nonneg)
  have inv : ν.map (fn132 p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable3 _) hI, hν _ (measurable3 _ hI), hν _ hI,
      ← D.noneBig_comp_sqrt_eq hβ hE a (field44 hI)]
    rfl)
  have eq := eq_restrictIco3 hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable3 _).aemeasurable, inv])
  rw [D.eq_restrictIco hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem noneBig_eq_bigSum_eq (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.noneBigSumEq β E a f = val ((D.bigSumUnivEqGtOmit β fun α => E (some α)).step a) * nrm (D.field118 f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have field44 : AdmissibleWt p (I.indicator 1) := (AdmissibleWt.const 1).indicator2 hI
    rw [e, D.noneBig_smul_eq_pow hβ hE a field44, D.smul field44 (hE.one_one none), nrm_smul_eq_mul_nrm, mul_pow, D.nrm_field_indicator_one hE hI,
      D.noneBig_indicator_one_eq hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : AdmissibleWt p f := admissibleWt2 f
    have a4 : AdmissibleWt p g := admissibleWt2 g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.noneBig_add_eq_noneBig hβ hE a pf a4 zero, hf, hg, D.add pf a4 (hE.one_one none), nrm_pow_eq_nrm_pow_add_nrm,
      D.inner__eq pf a4 (hE.one_one none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem noneBig_eq_bigSum_eq_gt_some_step (hp : 3 ≤ p) (hγ : AdmissibleWt p γ) :
    D.noneBigSumEq β E a γ = val ((D.bigSumUnivEqGtOmit β fun α => E (some α)).step a) * nrm (D.field118 γ (E none)) ^ 2 := by
  have := D.isFiniteMeasure4
  obtain ⟨f, hf⟩ := hγ.simpleFunc_ge_zero_tendsto D.ico_one_eq_zero2
  have imp2 : Tendsto (fun n => dist (D.field118 (f n) (E none)) (D.field118 γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.dist_pow_eq_integral_pow (admissibleWt2 _) hγ (hE.one_one none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have h9 : Tendsto (fun n => √(D.noneBigSumEq β E a (f n))) atTop (𝓝 √(D.noneBigSumEq β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.aux391 hβ hE a (admissibleWt2 _) hγ) imp2)
  have x4 := ((((tendsto_iff_dist_tendsto_zero.2 imp2).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.bigSumUnivEqGtOmit β fun α => E (some α)).step a))).sqrt
  simp only [D.noneBig_eq_bigSum_eq hβ hE a hp] at h9
  exact (Real.sqrt_inj (RFiltration.zero_le_integralUniv _ _ _) (mul_nonneg (ValLattice.zero_le28 _) (sq_nonneg _))).1
    (tendsto_nhds_unique h9 x4)
end ImpGeZeroImpOmega

end CoreLib.ModP

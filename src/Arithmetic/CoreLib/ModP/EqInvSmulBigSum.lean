module

public import Arithmetic.CoreLib.ModP.EqGtZeroTransEq
public import Arithmetic.CoreLib.ModP.CompatEqFieldDefFact
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSExistsVarPath
open MetricCone VecImpCovec
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {L : Type}

theorem bigSum_eq_bigSum_eq_gt2 {K : Type} [Field K] {M N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (h) (s : Finset L) (u : L → M.F) :
    FinSystem.fn101 φ h (bigSum s u) = bigSum s fun l => FinSystem.fn101 φ h (u l) := by
  unfold bigSum
  induction s.toList with
  | nil => exact zero_eq_zero29 φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, eq551, ih, List.map_cons, List.foldr_cons]

theorem eq_dimOf_unit_field2 (B : FinSystemZeroFbarMassTotalOf p M) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (d : Vec p) :
    B.F γ d = FinSystem.fn101 B.φ (B.dimOf Unit) ((B.B.field44 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem eq_dimOf_unit_field (B : FinSystemZeroFbarMassTotalOf p M) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (φ : Covec p) :
    B.H γ φ = FinSystem.fn101 B.φ (B.dimOf Unit) ((B.B.field44 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem aux180 (B : FinSystemZeroFbarMassTotalOf p M) (ι : ℕ ↪ ℕ) : ∃ B' : FinSystemZeroFbarMassTotalOf p M, ∀ γ, AdmissibleWt p γ →
    (∀ d, B'.F γ d = B.F γ (lmapDomainDefCovec ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (fn174 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.eq52 B.mass ι, B.φ, B.dimOf⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [eq_dimOf_unit_field2 _ hγ, eq_dimOf_unit_field2 _ hγ]
    exact congrArg (fun X : VecImpCovec _ => FinSystem.fn101 B.φ _ (X.F d)) (B.B.field_eq_field2 B.mass ι ⟨γ, hγ⟩)
  · rw [eq_dimOf_unit_field _ hγ, eq_dimOf_unit_field _ hγ]
    exact congrArg (fun X : VecImpCovec _ => FinSystem.fn101 B.φ _ (X.H φ)) (B.B.field_eq_field2 B.mass ι ⟨γ, hγ⟩)

def one2 {c : ℝ≥0} (hc : 0 < c) (γ : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ fn132 p c), (admissibleWt_comp (p := p) γ.2 hc).smul _⟩

theorem one_eq_zero_or {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : ImpGeZeroDivMeasurable (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (one2 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (one2 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (one2 hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (fn132 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : fn132 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (mem_ico_one4 (NNReal.coe_pos.2 hc) hμ).1), fn132, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_one_mul_one {c : ℝ≥0} (hc : 0 < c) (γ γ' : ImpGeZeroDivMeasurable (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (fn132 p c) =
      n * ∫ μ, ((one2 hc γ).1 μ * (one2 hc γ').1 μ : ℝ) ∂m := by
  have field91 : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable3 _).aemeasurable field91.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [one2, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem eq_inv_smul_bigSum (B : FinSystemZeroFbarMassTotalOf p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : Pred24 t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : FinSystemZeroFbarMassTotalOf p M, ∀ γ, AdmissibleWt p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • bigSum Finset.univ fun l => B.F (γ ∘ fn132 p c) (lmapDomainDefCovec (t l) d)) ∧
      ∀ φ, IsFinCovec p φ → B'.H γ φ = c⁻¹ • bigSum Finset.univ fun l => B.H (γ ∘ fn132 p c) (fn174 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := of_exists8 (p := p) ht Finset.univ
  let Y : ImpGeZeroDivMeasurable → L → VecImpCovec (B.a.comp δ) := fun γ => fn246 ht hδ (B.B.field44 (one2 hc γ))
  have compat : ∀ γ γ' l l', ZeroAndZero (Y γ l) (Y γ' l') := fun γ γ' => zeroAnd12 ht hδ (B.B.zeroAnd11 _ _)
  have prod : ∀ γ γ' l l', eq63 (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((one2 hc γ).1 μ * (one2 hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [eq_zero107 ht hδ (B.B.zeroAnd11 _ _), B.B.inner__eq]
  choose Z hF hH hV hU using fun γ => eq_eq_eq B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have fn230 : ∀ γ γ' l, ZeroAndZero (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := eqGtZeroTransEq Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (fn132 p c))
    (by rw [Measure.smul_apply, map_ico_one_eq B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (fn230 γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.dimOf⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [eq_dimOf_unit_field2 _ hγ, smul_bigSum_eq_bigSum_eq_gt_smul]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((bigSum_eq_bigSum_eq_gt2 _ _ _ _).trans (bigSum_eq_bigSum4 fun l _ => ?_))
      exact (eq_dimOf_unit_field2 B (one2 hc ⟨γ, hγ⟩).2 _).symm.trans (B.zModNeZeroImpSmul (admissibleWt_comp hγ hc) _ (lmapDomain_ne_zero hd))
    · rw [eq_dimOf_unit_field _ hγ, smul_bigSum_eq_bigSum_eq_gt_smul]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((bigSum_eq_bigSum_eq_gt2 _ _ _ _).trans (bigSum_eq_bigSum4 fun l _ => ?_))
      exact (eq_dimOf_unit_field B (one2 hc ⟨γ, hγ⟩).2 _).symm.trans (B.zModNeZeroImpSmul2 (admissibleWt_comp hγ hc) _ (hφ.fn174 _))
  · have one : ∀ l, eq63 (Y γ l) (Z γ') = ∫ μ, ((one2 hc γ).1 μ * (one2 hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [eq63, inner__eq_inner_]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (fn230 γ γ')).2, integral_one_mul_one hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.field_nrmStar B.mass _ fun μ => one_eq_zero_or hc hγ).eq52 B.mass (t l)

end CoreLib.ModP.NSExistsVarPath

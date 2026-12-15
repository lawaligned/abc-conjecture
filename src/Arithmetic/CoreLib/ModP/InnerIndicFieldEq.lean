module

public import Arithmetic.CoreLib.ModP.CompatEqFieldDefFact
public import Arithmetic.CoreLib.ModP.Lemmas9
import Arithmetic.CoreLib.ModP.VariableOneConstZeroEq
import Arithmetic.CoreLib.ModP.Eqv4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSNeImpNe NSEqv

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
namespace MeasureFinIsFiniteMeasureSuppIco
open VecImpCovec
variable [IsAlgClosed K] (hM : M.totalOf = 1) {X : VecImpCovec a} (B : MeasureFinIsFiniteMeasureSuppIco X)
include hM
private theorem star_ptEmb_eq_ge (l : ℝ≥0) (s) : X.star l (ptEmb p s) =
    (2 : ℝ≥0) • (B.field44 ((ImpGeZeroDivMeasurable.const l).defEqSmulAdd.add (ImpGeZeroDivMeasurable.const l).smulAddOne)).fn203 s := by
  rw [star_eq_smul_star hM, ← (B.field_const_eqv_smul l).star hM, B.field_star_one_ptEmb hM, B.smul_eq_smul29]
theorem mem59 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : SysAction (GLfin p) M}
    {b : SysAction (GLfin p) N} (hN : N.totalOf = 1) {X : VecImpCovec a} {X' : VecImpCovec b} (B : MeasureFinIsFiniteMeasureSuppIco X) (B' : MeasureFinIsFiniteMeasureSuppIco X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.fn203 s, X'.fn203 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (ptEmb p s), X'.star l (ptEmb p s)) ∈ 𝒦) (γ s) :
    ((B.field44 γ).fn203 s, (B'.field44 γ).fn203 s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have fn230 : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := aux270 (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.variableOnePointZMod γ γ' s t, B'.variableOnePointZMod γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.variableOne_eq_variableOne hst e).symm (B'.variableOne_eq_variableOne hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.variableOne_add_eq_variableOne hst ..) (B'.variableOne_add_eq_variableOne hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.variableOne_smul_eq_smul ..) (B'.variableOne_smul_eq_smul ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.variableOne_eq_variableOne2 ..) (B'.variableOne_eq_variableOne2 ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.variableOne_const_zero_eq ..) (B'.variableOne_const_zero_eq ..) (fn230 ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.variableOne_const_zero_eq ..).trans (B.one.fn203 s)) ((B'.variableOne_const_zero_eq ..).trans (B'.one.fn203 s)) (hl s))
    (fun l _ s t _ => mem (B.variableOne_const_zero_eq ..) (B'.variableOne_const_zero_eq ..)
      (fn230 (mem (B.star_ptEmb_eq_ge hM l s).symm (B'.star_ptEmb_eq_ge hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := ne_and_ne_and s
    exact mem (B.variableOne_const_zero_eq ..).symm (B'.variableOne_const_zero_eq ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_and_ne_and s
    exact mem (B.variableOne_eq_ge_zero h₁ h₂ h₃ ..).symm (B'.variableOne_eq_ge_zero h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, imp2⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.dist_variableOne_lt hst supp (Measure.le_add_right le_rfl) hε imp2,
      B'.dist_variableOne_lt hst supp (Measure.le_add_left le_rfl) hε imp2⟩⟩
theorem cone2 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.fn203 s ∈ 𝒦) (hf : ∀ l s, X.star l (ptEmb p s) ∈ 𝒦) (γ s) :
    (B.field44 γ).fn203 s ∈ 𝒦 :=
  B.mem59 hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem zero_le_inner__field {u : M.F} (h : ∀ s, 0 ≤ inner_ (X.fn203 s) u) (γ s) : 0 ≤ inner_ ((B.field44 γ).fn203 s) u := by
  refine B.cone2 hM {z | 0 ≤ inner_ z u} (isClosedConvex_abs_zero_le u).1 (smul_mem_abs_zero u) (mem_abs_zero_le u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_mem_inner__le2 p _ _ _ u)
  exact smul_mem_abs_zero u l _ (h _)
theorem inner__indic_field_eq (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsFinCovec p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → RFiltration.Pred37 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsFinCovec p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    inner_ (RFiltration.indic S) ((B.field44 γ).F d) = 0 ∧ inner_ (RFiltration.indic S) ((B.field44 γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := one_zero_eq_inv hφ hd
  obtain ⟨N, hN⟩ := zero_eq7 g (hg' ▸ hn)
  have move : ∀ g z, inner_ z (a.unit2 g⁻¹ (RFiltration.indic S)) = inner_ (RFiltration.indic S) (a.unit2 g z) := fun g z => by
    rw [← inner__unit_eq_inner_3 (a := a) g, ← SysAction.unit_mul_eq_unit, mul_inv_cancel, SysAction.unit_one_eq, inner__eq_inner_]
  have fn206 : ∀ l > N, ∀ s, 0 ≤ inner_ (a.unit2 (theoremAtSwapTheorem p 1 l) ((B.field44 γ).fn203 s)) (a.unit2 g⁻¹ (RFiltration.indic S)) := by
    intro l hl s
    rw [move, ← SysAction.unit_mul_eq_unit, ← move]
    refine B.zero_le_inner__field hM (fun s => ?_) γ s
    rw [move, inner__eq_zero26 X _ fun s t hst => h _ _ ((isFinCovec_absInfty t).aux49 _) (hN l hl t) ?_]
    rw [aux49, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact absInfty_eq_zero_iff_eq.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := zero_mem_and_zero (B.field44 γ) (isClosedConvex_abs_zero_le _).1 (smul_mem_abs_zero _) (mem_abs_zero_le _) N fn206
  rw [Set.mem_ofPred_eq, move, (B.field44 γ).gLfinNeZeroImpUnit _ _ (ne_zero12 0), hg, (B.field44 γ).zModNeZeroImpSmul _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.field44 γ).gLfinImpUnit _ _ (isFinCovec_coordFn 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.field44 γ).aux482 hφ hd).inner__inner__le (RFiltration.indic S)
  constructor <;> linarith
theorem pred5 (S : M.Sub Unit) (h : ∀ d φ, IsFinCovec p φ → φ d ≠ 0 → RFiltration.Pred37 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsFinCovec p φ) (hd : φ d ≠ 0) :
    inner_ (RFiltration.indic S) ((B.field44 γ).F d) = 0 ∧ inner_ (RFiltration.indic S) ((B.field44 γ).H φ) = 0 :=
  B.inner__indic_field_eq hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end MeasureFinIsFiniteMeasureSuppIco
theorem MeasureFinIsFiniteMeasureSuppIco.aux70 [IsAlgClosed K] (hM : M.totalOf = 1) (i : HomTov747052DimOf a b) (X : VecImpCovec a)
    (B : MeasureFinIsFiniteMeasureSuppIco (X.fn266 i)) : Nonempty (MeasureFinIsFiniteMeasureSuppIco X) := by
  have fn206 := B.cone2 ((totalOf_eq_totalOf2 i.eq54.toFintypeSubImp).trans hM) _ (isClosed_range_unit i) (smul_mem_unit i)
    (mem_unit5 i) (fun s => ⟨_, (VecImpCovec.eq_unit5 i X s).symm⟩) fun l s => ⟨_, (VecImpCovec.star_eq_unit_star hM i X l _).symm⟩
  choose Z eqGt5 using fun γ => eqv9 i (fn206 γ)
  have hf : ∀ γ, i.unit2 ((Z γ).f 0) = (B.field44 γ).f 0 := fun γ => (eqGt5 γ).1
  have hh : ∀ γ, i.unit2 ((Z γ).h 0) = (B.field44 γ).h 0 := fun γ => (eqGt5 γ).2
  have back : ∀ γ, (B.field44 γ).Eqv ((Z γ).fn266 i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.unit2 (x ⊞₂ y) = i.unit2 x ⊞₂ i.unit2 y := eq551 _ _
  have smul : ∀ (c : ℝ≥0) x, i.unit2 (c • x) = c • i.unit2 x := smul_eq_smul42 _ _
  have inj := injective_unit i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' arg49 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' arg49 e
    exact ⟨(VecImpCovec.zeroAnd_iff_zeroAnd2 i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [VecImpCovec.f, VecImpCovec.smul_eq_smul12, VecImpCovec.f, VecImpCovec.smul_eq_smul12, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [VecImpCovec.h, VecImpCovec.smul_eq_smul19, VecImpCovec.h, VecImpCovec.smul_eq_smul19, smul, hh])))⟩
  · rw [← B.inner__eq, VecImpCovec.eq63, VecImpCovec.eq63, ← hf, ← hf]
    exact (inner__eq_inner_15 _ _ _ _).symm
  · exact (VecImpCovec.nrmStar_iff_nrmStar hM i).1
      ((B.setImpGeOne I γ e).congr ((totalOf_eq_totalOf2 i.eq54.toFintypeSubImp).trans hM) (back γ))

end CoreLib.ModP

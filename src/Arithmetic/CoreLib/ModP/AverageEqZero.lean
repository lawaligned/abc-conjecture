module

public import Arithmetic.CoreLib.ModP.OppositeOfRVCoordsOnLeSub
public import Arithmetic.CoreLib.ModP.IntegralDimOfTheorem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity FinSystem

theorem le_zero5 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X]

theorem nrm_aux_eq_mul {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, nrm (z i) = c)
    (h : ∀ N, inner_ (aux14 z N) (z N) = 0) (N : ℕ) : nrm (aux14 z N) = c * √N := by
  have sq : nrm (aux14 z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [aux14]
    | succ N ih => rw [aux14, nrm_pow_eq_nrm_pow_add_nrm, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (zero_le_nrm _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem ZeroZero.aux14 {𝒦 : Set X} (h : ZeroZero 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : aux14 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction Ren X] [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem inPolar9 {x : X} (g : ℕ → Ren) (h : ∀ N, inner_ (aux14 (fun i => g i • x) N) (g N • x) = 0) : InPolar x := by
  intro p hp
  refine le_zero5 (D := nrm p * nrm x) fun N _ => ?_
  have hn : ∀ i, nrm (g i • x) = nrm x := fun i => by rw [nrm, ← smul_zero_eq_zero3 (g i), _root_.dist_smul, nrm]
  have h₁ := sum_mem_range_inner__le_inner__aux p (fun i => g i • x) N
  have h₂ : ∀ i, inner_ p (g i • x) = inner_ x p := fun i => by rw [← hp (g i), inner_SmulEqInner_, hp, inner__eq_inner_]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← nrm_aux_eq_mul (zero_le_nrm x) hn h]
  exact h₁.trans ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _))

theorem nrm_aux_eq_gt {I σ J} (h : DisjointUnionPairwise ∅ I σ J) {x : X} (hN : InPolar x) (hx : SupportedIn I x) {N : ℕ}
    (pos : 0 < N) : nrm (aux14 (fun i => σ i • x) N) ≤ nrm x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := dist_geZero_eq_gt_smul_projAbs_pow h (u := x) (by simpa using hx) pos
  rw [projAbs_empty_eq_projAbs hx, (inPolar_iff_projAbs_eq x).1 hN, ← nrm, geZeroInv, nrm_smul_eq_mul_nrm, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (zero_le_nrm _) (mul_nonneg (zero_le_nrm _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : FieldSystem K} {ι : Type} [Fintype ι]

theorem average_eq_zero {x : W.M.F} (h : InPolar x) : x.average = 0 := by
  have inv : ∀ c, RenSmulEq (RFiltration.const c : W.M.F) := fun c g =>
    RFiltration.pushforward_const_eq_const _ (W.fintypeSubDimOf g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [inner__eq_inner_, RFiltration.inner__const_eq_mul] at h₁ h₂
  linarith

theorem sum_mem_range_integralDim (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, integralDimOfTheorem (z i) S ≤ integralDimOfTheorem (aux14 z N) S := by
  induction N with
  | zero =>
    have e : dimOfEqStep (0 : W.M.F) S = 0 := funext fun a => by
      rw [dimOfEqStep, RFiltration.zero_rFiltration_step_zero]; split_ifs <;> simp [dimOf_bot_sub_eq]
    simp [aux14, integralDimOfTheorem, e]
  | succ N ih => rw [Finset.sum_range_succ, aux14]; linarith [integralDim_add_integralDim_le_integralDim (aux14 z N) (z N) S]

theorem integralDim_smul_app_eq (g : Ren) (x : W.M.F) (S : W.M.Sub ι) : integralDimOfTheorem (g • x) ((W.act.hom g).app ι S) = integralDimOfTheorem x S := by
  simp only [integralDimOfTheorem, dimOfEqStep, W.smul_eq11, W.eqEq_step_eq_app, ← LatticeSystem.Hom.app_pow_eq_app, ← LatticeSystem.Hom.app_eq_app, W.fintypeSubDimOf]

theorem supportedIn {I : Finset CoordIdx} {x : VarPath CoordIdx} (h : x.Tame I) : SupportedIn I (W.F x) := fun g _ hg hd => by
  rw [W.smul_eq11, W.eqEq_eq_move_one g ⟨I, h⟩, h.move_eq3 hg hd.symm]

theorem app_eq {I : Finset CoordIdx} {S : W.M.Sub ι} (hS : LatticeSystem.Struct70 (absExistsDisjoint W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg tendstoAtTop => congrArg (RFiltration.step · a) (supportedIn hx g J hg tendstoAtTop)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => LatticeSystem.Hom.appBotEqBot _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [LatticeSystem.Hom.app_eq_app, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [LatticeSystem.Hom.appEqApp2, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [LatticeSystem.Hom.fintypeMatrix2, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [LatticeSystem.Hom.fintypeMatrix3, h.2 g J hg hd]⟩

theorem integralDim_le_zero {I : Finset CoordIdx} {x : W.M.F} (hN : InPolar x) (hx : SupportedIn I x) {S : W.M.Sub ι}
    (hS : LatticeSystem.Struct70 (absExistsDisjoint W I) ι S) : integralDimOfTheorem x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := app_eq hS
  obtain ⟨σ, J, hσ, tendstoAtTop⟩ := aux385 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := zero_le_and_integralDim S
  refine le_zero5 (D := C * nrm x) fun N pos => ?_
  have e : ∀ i, integralDimOfTheorem (σ i • x) S = integralDimOfTheorem x S := fun i => by
    rw [← integralDim_smul_app_eq (σ i) x S,
      fix (σ i) _ (hσ.aux65 i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (tendstoAtTop i).symm⟩)]
  have h₁ := sum_mem_range_integralDim (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (nrm_aux_eq_gt hσ hN hx pos) hC))

theorem integralDim_eq_zero2 {I : Finset CoordIdx} {x : W.M.F} (hN : InPolar x) (hx : SupportedIn I x)
    (ind : ∀ U ∈ absExistsDisjoint W I, inner_ (RFiltration.indic U) x = 0) {S : W.M.Sub ι} (hS : LatticeSystem.Struct70 (absExistsDisjoint W I) ι S) :
    integralDimOfTheorem x S = 0 :=
  integralDim_eq_zero (average_eq_zero hN) (fun _ _ _ h => integralDim_le_zero hN hx h) (fun U hU => by rw [integralDim_eq_inner__indic, ind U hU]) hS

theorem inner__eq_zero2 {I : Finset CoordIdx} {x y : W.M.F} (hN : InPolar x) (hx : SupportedIn I x)
    (ind : ∀ U ∈ absExistsDisjoint W I, inner_ (RFiltration.indic U) x = 0) (hy : StepDefPred W I y) : inner_ x y = 0 :=
  inner__eq_zero4 (average_eq_zero hN) (fun _ hS => integralDim_eq_zero2 hN hx ind hS) hy

theorem inner__indic_eq_dimOf {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, dimOf (U ⊓ x.step a) = dimOf U * dimOf (x.step a)) :
    inner_ (RFiltration.indic U) x = dimOf U * x.average := by
  have top : dimOf (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.average, ← RFiltration.inner__const_eq_mul, ← RFiltration.indic_top_eq_const, RFiltration.inner__indic_eq_integral_step_sub_le, RFiltration.inner__indic_eq_integral_step_sub_le,
    ← integral_const_mul]
  simp only [eq_dimOf, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end CoreLib.ModP

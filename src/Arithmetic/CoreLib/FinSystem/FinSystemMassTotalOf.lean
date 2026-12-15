module

public import Arithmetic.CoreLib.FinSystem.AverageEqAverage

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub MetricCone

namespace FinSystem
section Classes
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def Step2 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem Step2.trivObj (c : LatticeSystem.Closed2 𝒲) : Step2 𝒲 0 := fun a => by
  rw [RFiltration.zero_rFiltration_step_zero]
  split_ifs
  exacts [c.aux410 Unit, c.bot Unit]
theorem Step2.smul (c : LatticeSystem.Closed2 𝒲) {y : M.F} (hy : Step2 𝒲 y) (t : ℝ≥0) : Step2 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_ge_zero_smul]; exact Step2.trivObj c
  · exact fun a => RFiltration.smul_step_step ht y a ▸ hy _
theorem Step2.fn210 (C : M.FinAddOne) (c : Fin C.n → ℝ) {y : M.F} (hy : Step2 𝒲 y) :
    Step2 (C.absExistsFinImpSub 𝒲) (C.fn210 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem Step2.fn239 (C : M.FinAddOne) {y : M.F} (hy : Step2 𝒲 y) : Step2 (C.absExistsMemEqVariable 𝒲) (C.fn239 y) :=
  fun _ => ⟨_, hy _, rfl⟩

def FinAddOne.Eq8 (C : M.FinAddOne) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem FinAddOne.Eq8.mem61 {C : M.FinAddOne} {z : M.F} (hC : C.Eq8 z) (c : LatticeSystem.Closed2 𝒲) (hz : Step2 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.aux410 Unit, c.bot Unit, hz a]
theorem and_nrm_smul_le (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.FinAddOne) (c : Fin C.n → ℝ), C.Eq8 T ∧ nrm (C.fn210 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := eq_top_or_eq_bot_or_exists (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, MetricCone.zero_ge_zero_smul, RFiltration.zero_rFiltration_step_zero]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (RFiltration.smul_step_step h T a)⟩)]

variable (h : M.Indep 𝒲 h6) (c : LatticeSystem.Closed2 𝒲) (c' : LatticeSystem.Closed2 h6)
include h c c'
theorem Indep.eq463 {x y z : M.F} (hx : Step2 𝒲 x) (hy : Step2 𝒲 y) (hz : Step2 h6 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine RFiltration.eq154 fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.pow_eq_pow c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [pow_unit_eq2] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.FinAddOne} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem FinAddOne.eq524 (l : Fin C.n → ℝ) {y z : M.F} (hy : Step2 𝒲 y) (hz : Step2 h6 z) :
    C.fn210 l (y ⊞₂ z) = C.fn210 l y ⊞₂ C.fn239 z := by
  rw [← C.zero8, C.eq508 l 0 fun j a b => FinAddOne.le211 h c c' hC j (hy a) (hz b), add_zero]
theorem FinAddOne.eq534 {y z : M.F} (hy : Step2 h6 y) (hz : Step2 h6 z) :
    C.fn239 (y ⊞₂ z) = C.fn239 y ⊞₂ C.fn239 z := by
  refine (RFiltration.eq259 (fun a b => ?_) (by simp only [C.average_eq_average3, RFiltration.average_eq_average_add_average, le_refl])).symm
  rw [C.step_eq_defFin_unit, C.step_eq_defFin_unit, C.step_eq_defFin_unit, ← FinAddOne.defFin_eq_defFin2 h c c' hC (hy a) (hz b)]
  exact (C.defFinAddEq Unit).monotone (RFiltration.step_le_step_add y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.totalOf = 1) (fn94 : ExistsEqOne v) (C : M.FinAddOne) (l : Fin C.n → ℝ)
include hm

theorem FinAddOne.abs_heightFn_abs_le {V : M.F} (hV : V.average = 0) : |C.heightFn l| ≤ nrm (C.fn210 l V) := by
  have := RFiltration.abs_average_abs_le_nrm (L := C.eq53.Sub Unit) (C.totalOf_eq_totalOf.trans hm) (C.fn210 l V)
  rwa [C.average_eq_average_sub, hV, zero_sub, abs_neg] at this

include fn94
theorem FinAddOne.eq_gt_eq_gt_sub_card_mul (y : κ → M.F) (β : κ → ℝ) :
    fn254 v (fun i => C.fn210 l (y i)) β = fn254 v (fun i => C.fn239 (y i)) β - Fintype.card ρ * C.heightFn l := by
  have h₁ := eq_gt_le_add_card_mul_average (C.totalOf_eq_totalOf.trans hm) fn94 (C.fn210 l 0) (fun i => C.fn210 0 (y i)) β
  have h₂ := eq_gt_le_add_card_mul_average (C.totalOf_eq_totalOf.trans hm) fn94 (C.fn210 (-l) 0) (fun i => C.fn210 l (y i)) β
  have e : C.heightFn (-l) = -C.heightFn l := by simp [FinAddOne.heightFn]
  simp only [C.zero_eq_add, add_zero, neg_add_cancel, C.average_eq_average_sub, RFiltration.zero_average_eq_zero, e] at h₁ h₂
  simp only [C.zero8] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.heightFn l| ≤ η)
include hη
theorem FinAddOne.eq_gt_le_add (y : κ → M.F) (β : κ → ℝ) :
    fn254 v (fun i => C.fn210 l (y i)) β ≤ fn254 v y β + Fintype.card ρ * η := by
  have h₁ : fn254 v (fun i => C.fn239 (y i)) β ≤ fn254 v y β := eq_gt_unit_le hm fn94 C.eqDefFinEq y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.eq_gt_eq_gt_sub_card_mul hm fn94]
  linarith
theorem FinAddOne.sub_card_mul_le {T : M.F} (hT : T.average = 0) (field57 : ∀ a, T.lawOn {a} = 0) (hC : C.Eq8 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ fn254 v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ fn254 v (fun i => C.fn210 l (y i)) β := by
  have h₁ : L ≤ fn254 v (fun i => C.fn239 (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (eq_gt_smul_le hm fn94 hT field57 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.eq_gt_eq_gt_sub_card_mul hm fn94]
  linarith
end Degree

variable {K : Type} [Field K] {M : FinSystem.{u} K} {𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure FinSystemMassTotalOf (𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FinSystem.{u} K
  mass : N.totalOf = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  fintypeSetSub : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : LatticeSystem.Closed2 𝒱
  closed' : LatticeSystem.Closed2 fintypeSetSub
  indep : N.Indep 𝒱 fintypeSetSub
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, Step2 𝒲 y → Step2 𝒱 (G y)
  steps' : ∀ y, Step2 h6 y → Step2 fintypeSetSub (G' y)
  small : nrm (G (ϱ • T)) ≤ η
  nrmSmulLe : nrm (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, ExistsEqOne v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, Step2 𝒲 (y i)) → (∀ i, Step2 h6 (y' i)) →
      fn254 v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ fn254 v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, ExistsEqOne v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, Step2 𝒲 (y i)) → (∀ i, Step2 h6 (y' i)) →
      (∀ (σ : ℝ≥0) i, Step2 h6 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ fn254 v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ fn254 v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem nonempty_finSystem5 (hm : M.totalOf = 1) (h : M.Indep 𝒲 h6) (c : LatticeSystem.Closed2 𝒲) (c' : LatticeSystem.Closed2 h6) {T T' : M.F}
    (hT : Step2 𝒲 T) (hT' : Step2 h6 T') (m₀ : T.average = 0) (m₀' : T'.average = 0) (field57 : ∀ a, T.lawOn {a} = 0)
    (na' : ∀ a, T'.lawOn {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (FinSystemMassTotalOf 𝒲 h6 T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := and_nrm_smul_le T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := and_nrm_smul_le (C.fn239 T') ϱ hη
  have h8 := hC.mem61 c hT
  have hm₁ := C.totalOf_eq_totalOf.trans hm
  have h₁ : C.eq53.Indep (C.absExistsMemEqVariable h6) (C.absExistsFinImpSub 𝒲) := Indep.symm (FinAddOne.indep_absExists h c h8)
  have c₁ := FinAddOne.closed2_absExists c h8
  have c₁' := FinAddOne.closed2_absExists2 h c c' h8
  have x2 := hC'.mem61 c₁' (hT'.fn239 C)
  have fn162 : |C.heightFn l| ≤ η := (C.abs_heightFn_abs_le hm l (by rw [RFiltration.smul_average_eq_mul, m₀, mul_zero])).trans hl
  have h9 : |C'.heightFn l'| ≤ η :=
    (C'.abs_heightFn_abs_le hm₁ l' (by rw [RFiltration.smul_average_eq_mul, C.average_eq_average3, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, Step2 𝒲 y → Step2 h6 y' →
      C'.fn239 (C.fn210 l y) ⊞₂ C'.fn210 l' (C.fn239 y') = C'.fn210 l' (C.fn210 l (y ⊞₂ y')) := fun hy hy' => by
    rw [FinAddOne.eq524 h c c' h8 l hy hy', eq70 (C.fn210 l _),
      FinAddOne.eq524 h₁ c₁' c₁ x2 l' (hy'.fn239 C) (hy.fn210 C l), eq70]
  refine ⟨{
    N := C'.eq53
    mass := C'.totalOf_eq_totalOf.trans hm₁
    𝒱 := C'.absExistsMemEqVariable (C.absExistsFinImpSub 𝒲)
    fintypeSetSub := C'.absExistsFinImpSub (C.absExistsMemEqVariable h6)
    closed := FinAddOne.closed2_absExists2 h₁ c₁' c₁ x2
    closed' := FinAddOne.closed2_absExists c₁' x2
    indep := Indep.symm (FinAddOne.indep_absExists h₁ c₁' x2)
    G y := C'.fn239 (C.fn210 l y)
    G' y := C'.fn210 l' (C.fn239 y)
    steps y hy := (hy.fn210 C l).fn239 C'
    steps' y hy := (hy.fn239 C).fn210 C' l'
    small := (C'.nrm_eq_nrm5 _).trans_le hl
    nrmSmulLe := by rwa [C.smul_eq_smul44]
    upper := fun fn94 y y' β hy hy' => ?_
    lower := fun fn94 y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.eq_gt_le_add hm₁ fn94 l' h9 (fun i => C.fn210 l (y i ⊞₂ y' i)) β,
      C.eq_gt_le_add hm fn94 l fn162 (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.sub_card_mul_le hm₁ fn94 l' h9 ((C.average_eq_average3 T').trans m₀') (fun a => by rw [C.lawOn_eq_lawOn5, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.fn239 T' ⊞₂ C.fn210 l (y i ⊞₂ y' i) = C.fn210 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [FinAddOne.eq524 h c c' h8 l (hy i) (hy' i), FinAddOne.eq524 h c c' h8 l (hy i) (hs σ i),
        FinAddOne.eq534 h c c' h8 (hT'.smul c' σ) (hy' i), C.smul_eq_smul44, eq70 (C.fn210 l _),
        eq70 (C.fn210 l _),
        h₁.eq463 c₁' c₁ ((hT'.fn239 C).smul c₁' σ) ((hy' i).fn239 C) ((hy i).fn210 C l)]
    simp only [e]
    refine C.sub_card_mul_le hm fn94 l fn162 m₀ field57 hC _ β fun τ => ?_
    simp only [fun i => (h.eq463 c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end FinSystem
end CoreLib

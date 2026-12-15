module

public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel
public import Arithmetic.CoreLib.FinSystem.AppEqOneMapSupEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone FinSystem LatticeSystem LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : FinSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dimOf_eq_pow_eq_card_mul_dimOf (X : M.Sub Unit) : dimOf (M := M) (X.pow ι) = Fintype.card ι * dimOf X := by
  rw [dimOf, ← bot_sub_unit_pow (ι := ι), M.rel_pow_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast, dimOf]

theorem dimOf_eq_pow_le (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    dimOf (M := M) (A ⊓ X.pow ι) ≤ dimOf (M := M) (A ⊓ pullback t ⊥ ⊓ X.pow ι) + dimOf (M := M) (A.map t ⊓ X.pow κ) := by
  have h : dimOf (M := M) ((A ⊓ X.pow ι).map t) ≤ dimOf (M := M) (A.map t ⊓ X.pow κ) :=
    dimOf_le_dimOf2 ((map_le_map t _ _).trans (inf_le_inf_left _ (pow_map_le_pow t X)))
  rw [dimOf_eq_dimOf_map t, inf_right_comm]
  linarith

theorem dimOf_eq_dimOf2 (t : Matrix κ ι R) (B : M.Sub κ) :
    dimOf (M := M) (⊤ : M.Sub ι) + dimOf (M := M) (B ⊓ map t ⊤) = dimOf (M := M) (B.pullback t) + dimOf (M := M) (map t ⊤) := by
  rw [dimOf_eq_dimOf_map t (B.pullback t), dimOf_eq_dimOf_map t ⊤, pullback_map_eq, ← pullback_eq_pullback, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem dimOf_eq_top_pow (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    dimOf (M := M) (⊤ ⊓ X.pow ι) + dimOf (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      dimOf (M := M) (B.pullback t ⊓ X.pow ι) + dimOf (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (map_le_map2 t le_top) (pow_map_le_pow t X)
  have h₁ := ModularVal.sub_le_sub4 (L := M.Sub κ) B le
  have h₂ := dimOf_eq_dimOf_map (M := M) t (X.pow ι)
  have h₃ := dimOf_eq_dimOf_map (M := M) t (X.pow ι ⊓ B.pullback t)
  rw [pullback_map_eq_map, inf_assoc, ← pullback_eq_pullback, inf_bot_eq, inf_comm _ B] at h₃
  simp only [eq_dimOf] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.pullback t)]
  linarith

def dimOfEqStep (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  dimOf (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then dimOf S else 0
def integralDimOfTheorem (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, dimOfEqStep x S a

theorem integralDim_eq_inner__indic (x : M.F) (S : M.Sub Unit) : integralDimOfTheorem x S = inner_ (RFiltration.indic S) x := by
  simp only [integralDimOfTheorem, dimOfEqStep, pow_unit_eq2, RFiltration.inner__indic_eq_integral_step_sub_le, eq_dimOf]

theorem dimOf_eq_zero2 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : dimOfEqStep x S = 0 := by
  funext a
  simp [dimOfEqStep, eq250 S ⊥, dimOf_bot_sub_eq]

section Power
variable (M ι) [Nonempty ι]
theorem card_ge_zero_inv : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev SubVariableDef : Type := (M.fn250 _ (card_ge_zero_inv ι)).Sub ι
variable {M ι}
def theoremSubEq (S : M.Sub ι) : SubVariableDef M ι := S
theorem theoremSub_eq_dimOf_div (S : M.Sub ι) : val (theoremSubEq S) = dimOf S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, dimOf, div_eq_inv_mul]
  simp
variable (ι)
def eqGtPowEqGt : M.Sub Unit →o SubVariableDef M ι := ⟨fun U => U.pow ι, fun _ _ h => pow_le_pow6 h⟩
theorem eqGt_eq7 (U : M.Sub Unit) : val (eqGtPowEqGt ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [eq_dimOf U, ← mul_div_cancel_left₀ (dimOf U) this, ← dimOf_eq_pow_eq_card_mul_dimOf, ← theoremSub_eq_dimOf_div]
  rfl
theorem eqGt_top_sub_unit : eqGtPowEqGt ι (⊤ : M.Sub Unit) = ⊤ := pow_top_sub_unit_eq_top
def eq61 (x : M.F) : RFiltration (SubVariableDef M ι) := RFiltration.pushforward (eqGtPowEqGt ι) (eqGt_eq7 ι) (eqGt_top_sub_unit ι) x
theorem dist_eq_dist15 (x y : M.F) : dist (eq61 ι x) (eq61 ι y) = dist x y :=
  RFiltration.dist_pushforward_eq_dist2 _ _ _ (fun U V => pow_eq_pow3 U V) x y
theorem nrm_eq_nrm13 (x : M.F) : nrm (eq61 ι x) = nrm x := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x x).2
theorem eq547 (x y : M.F) : eq61 ι (x ⊞₂ y) = eq61 ι x ⊞₂ eq61 ι y :=
  RFiltration.pushforward_eq_pushforward _ _ _ x y (by
    rw [inner_, inner_, ← nrm_eq_nrm13 ι x, ← nrm_eq_nrm13 ι y, ← dist_eq_dist15 ι x y]; rfl)
variable {ι}
theorem dimOf_eq_card_mul (x : M.F) (S : M.Sub ι) (a : ℝ) : dimOfEqStep x S a = Fintype.card ι *
    (val (theoremSubEq S ⊓ (eq61 ι x).step a) - if a ≤ 0 then val (theoremSubEq S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (theoremSubEq S ⊓ (eq61 ι x).step a) = dimOf (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    theoremSub_eq_dimOf_div (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, theoremSub_eq_dimOf_div, dimOfEqStep, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem integralDim_eq_card_mul (x : M.F) (S : M.Sub ι) : integralDimOfTheorem x S = Fintype.card ι * inner_ (RFiltration.indic (theoremSubEq S)) (eq61 ι x) := by
  simp only [integralDimOfTheorem, dimOf_eq_card_mul, integral_const_mul, RFiltration.inner__indic_eq_integral_step_sub_le]
end Power

theorem integrable_dimOf (x : M.F) (S : M.Sub ι) : Integrable (dimOfEqStep x S) := by
  cases isEmpty_or_nonempty ι
  · rw [dimOf_eq_zero2]; exact integrable_zero _ _ _
  · exact funext (dimOf_eq_card_mul x S) ▸ (RFiltration.integrable_eq_gt_step_sub_le_zero2 _ _).const_mul _

theorem integralDim_add_integralDim_le_integralDim (x y : M.F) (S : M.Sub ι) : integralDimOfTheorem x S + integralDimOfTheorem y S ≤ integralDimOfTheorem (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [integralDimOfTheorem, dimOf_eq_zero2]
  · rw [integralDim_eq_card_mul, integralDim_eq_card_mul, integralDim_eq_card_mul, eq547, ← mul_add]
    exact mul_le_mul_of_nonneg_left (inner__add_inner__inner_ _ _ _) (Nat.cast_nonneg _)

theorem zero_le_and_integralDim (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integralDimOfTheorem x S ≤ C * nrm x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [integralDimOfTheorem, dimOf_eq_zero2]⟩
  · refine ⟨Fintype.card ι * nrm (RFiltration.indic (theoremSubEq S)), mul_nonneg (Nat.cast_nonneg _) (zero_le_nrm _),
      fun x => ?_⟩
    rw [integralDim_eq_card_mul, mul_assoc, ← nrm_eq_nrm13 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _)) (Nat.cast_nonneg _)

theorem integralDim_indic_aux_eq (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integralDimOfTheorem ((RFiltration.indic U).aux30 c) S = dimOf (M := M) (S ⊓ U.pow ι) + c * dimOf S := by
  cases isEmpty_or_nonempty ι
  · simp [integralDimOfTheorem, dimOf_eq_zero2, eq250 S ⊥, dimOf_bot_sub_eq]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : eq61 ι ((RFiltration.indic U).aux30 c) = (RFiltration.indic (eqGtPowEqGt ι U)).aux30 c := by
      rw [← RFiltration.pushforward_indic_eq_indic _ (eqGt_eq7 ι)  (eqGt_top_sub_unit ι)]; rfl
    have e' : val (theoremSubEq S ⊓ eqGtPowEqGt ι U) = dimOf (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      theoremSub_eq_dimOf_div (M := M) (S ⊓ U.pow ι)
    rw [integralDim_eq_card_mul, e, RFiltration.inner__aux_eq_inner__add_mul_average, RFiltration.inner__indic_eq, RFiltration.indic_average_eq, e', theoremSub_eq_dimOf_div]
    field_simp

theorem integralDim_top_sub_eq (x : M.F) : integralDimOfTheorem x (⊤ : M.Sub ι) = Fintype.card ι * x.average := by
  have e : ∀ a, dimOfEqStep x (⊤ : M.Sub ι) a = Fintype.card ι * dimOfEqStep x (⊤ : M.Sub Unit) a := fun a => by
    simp only [dimOfEqStep, top_inf_eq, dimOf_eq_pow_eq_card_mul_dimOf, dimOf_top_sub_eq, Fintype.card_unit]
    split_ifs <;> ring
  rw [integralDimOfTheorem, funext e, integral_const_mul, ← integralDimOfTheorem, integralDim_eq_inner__indic, RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul, one_mul]

theorem integralDim_bot_sub_eq (x : M.F) : integralDimOfTheorem x (⊥ : M.Sub ι) = 0 := by simp [integralDimOfTheorem, dimOfEqStep, dimOf_bot_sub_eq]

theorem integralDim_add_integralDim_le_integralDim_add {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, dimOf (M := M) (A ⊓ X.pow _) + dimOf (M := M) (B ⊓ X.pow _) ≤
      dimOf (M := M) (C ⊓ X.pow _) + dimOf (M := M) (D ⊓ X.pow _)) (e : dimOf A + dimOf B = dimOf C + dimOf D) :
    integralDimOfTheorem x A + integralDimOfTheorem x B ≤ integralDimOfTheorem x C + integralDimOfTheorem x D := by
  rw [integralDimOfTheorem, integralDimOfTheorem, integralDimOfTheorem, integralDimOfTheorem, ← integral_add (integrable_dimOf _ _) (integrable_dimOf _ _),
    ← integral_add (integrable_dimOf _ _) (integrable_dimOf _ _)]
  refine integral_mono ((integrable_dimOf _ _).add (integrable_dimOf _ _))
    ((integrable_dimOf _ _).add (integrable_dimOf _ _)) fun a => ?_
  have := h (x.step a)
  simp only [dimOfEqStep]
  split_ifs <;> linarith

theorem integralDim_add_integralDim_le (x : M.F) (A B : M.Sub ι) : integralDimOfTheorem x A + integralDimOfTheorem x B ≤ integralDimOfTheorem x (A ⊔ B) + integralDimOfTheorem x (A ⊓ B) :=
  integralDim_add_integralDim_le_integralDim_add (fun X => by
    simpa only [inf_comm (X.pow ι), eq_dimOf] using ModularVal.add_le_add9 (L := M.Sub ι) (X.pow ι) A B)
    (dimOf_add_dimOf_eq_dimOf_add_dimOf A B).symm

theorem integralDim_le_integralDim_pullback (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    integralDimOfTheorem x A ≤ integralDimOfTheorem x (A ⊓ pullback t ⊥ : M.Sub ι) + integralDimOfTheorem x (A.map t : M.Sub κ) := by
  have := integralDim_add_integralDim_le_integralDim_add (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ pullback t ⊥) (D := A.map t)
    (fun X => by simpa [dimOf_bot_sub_eq] using dimOf_eq_pow_le X t A) (by rw [dimOf_bot_sub_eq, dimOf_eq_dimOf_map t A]; ring)
  rwa [integralDim_bot_sub_eq, add_zero] at this

theorem integralDim_top_sub_add (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : integralDimOfTheorem x (⊤ : M.Sub ι) + integralDimOfTheorem x (B ⊓ map t ⊤ : M.Sub κ) ≤
    integralDimOfTheorem x (B.pullback t : M.Sub ι) + integralDimOfTheorem x (map t ⊤ : M.Sub κ) :=
  integralDim_add_integralDim_le_integralDim_add (fun X => dimOf_eq_top_pow X t B) (dimOf_eq_dimOf2 t B)

theorem integralDim_eq_zero {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.average = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Struct70 𝒰 ι S → integralDimOfTheorem x S ≤ 0) (gen : ∀ U ∈ 𝒰, integralDimOfTheorem x U = 0)
    {S : M.Sub ι} (hS : Struct70 𝒰 ι S) : integralDimOfTheorem x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], integralDimOfTheorem x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [integralDim_top_sub_eq, hm, mul_zero]
  have fn226 : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), Struct70 𝒰 ι A → Struct70 𝒰 ι B → integralDimOfTheorem x A = 0 → integralDimOfTheorem x B = 0 →
      integralDimOfTheorem x (A ⊔ B) = 0 ∧ integralDimOfTheorem x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := integralDim_add_integralDim_le x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have aux23 : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), Struct70 𝒰 ι A → integralDimOfTheorem x A = 0 →
      integralDimOfTheorem x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := integralDim_le_integralDim_pullback x t A
    have h₂ := le _ _ (a.inf ((Struct70.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact integralDim_bot_sub_eq x
  | inf a b ha hb => exact (fn226 _ _ _ a b ha hb).2
  | sup a b ha hb => exact (fn226 _ _ _ a b ha hb).1
  | map t a ha => exact aux23 _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := aux23 _ _ t ⊤ (.top ι) (top ι)
    have h₁ := integralDim_top_sub_add x t B
    have h₂ := (fn226 _ _ _ b ((Struct70.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem inner__eq_zero4 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.average = 0)
    (h : ∀ S, Struct70 𝒰 Unit S → integralDimOfTheorem x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.exists2 𝒰 Unit) : inner_ x y = 0 := by
  have step : ∀ a, inner_ (RFiltration.indic (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < nrm x + 1 := by linarith [zero_le_nrm x]
    obtain ⟨S, hS, imp2⟩ := hy a ((ε / (nrm x + 1)) ^ 2) (by positivity)
    have h₁ := abs_inner__sub_inner_ x (RFiltration.indic (y.step a)) (RFiltration.indic S)
    rw [inner__eq_inner_ x (RFiltration.indic S), ← integralDim_eq_inner__indic, h S hS, sub_zero, inner__eq_inner_] at h₁
    rw [← RFiltration.dist_indic_pow_eq_spread] at imp2
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) imp2)
    nlinarith [dist_nonneg (x := RFiltration.indic (y.step a)) (y := RFiltration.indic S)]
  simp [inner__eq_inner_ x, RFiltration.inner__eq_inner__indic_step_sub y, step, hm]

end CoreLib.ModP

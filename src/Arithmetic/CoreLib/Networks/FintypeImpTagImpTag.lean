module

public import Arithmetic.CoreLib.Networks.RelEqRel
import Arithmetic.CoreLib.Networks.EqGtOneAddLeAddLeftTheorem

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure FintypeImpTagImpTag (r : FintypeImpTagNamespace E E) : Prop where
  struct : r.Struct55
  fintypeImpTag : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ field47 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • field47, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨field47, β'⟩ a) m : ℝ) ^ θ
  fintypeImpTagImpTag : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.one_one ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace FintypeImpTagImpTag
variable {r : FintypeImpTagNamespace E E} (h : FintypeImpTagImpTag r) (ρ : ZeroImpSubUnitImp r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem aux27 : FintypeImpTagImpTag r.aux27 where
  struct := h.struct.aux27
  fintypeImpTag b a m ξ field47 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.sub6 ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.sub6 (Tag.sub6 ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.fintypeImpTagImpTag (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose ξ field47 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, e]
    exact this
  fintypeImpTagImpTag b a m ξ field47 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.sub6 ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.sub6 (Tag.sub6 ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.fintypeImpTag (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose ξ field47 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, FintypeImpMatrix.one_one, FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, Matrix.transpose_one]
    simp only [FintypeImpMatrix.one_one, Function.comp_def, Tag.sub6, neg_zero]

theorem oneOne_eq2 (ξ ζ : E) (c d : ℝ) : r.one_one ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.struct.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.struct.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [FintypeImpMatrix.one_one, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem fieldOne (ξ field47 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • field47, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨field47, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨field47, c'⟩]
  have hN : r.fn47 b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.fn47 b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.fn47 b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.fintypeImpTag b a (fun _ _ => 1) ξ field47 c c' θ hθ
  rw [NSFn4.option_eq_gt_elim3 ρ, NSFn4.option_eq_gt_elim3 ρ, ← Real.rpow_add' (NSFn4.zero_le39 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_low_eq, ← ρ.rel_low_eq, NSFn4.option_eq_gt_elim_eq] at hrel
  rw [← NSFn4.eq310]
  exact (NSFn4.relEqRel ρ.M).le41 hrel ((ρ.rel_low_eq _ _).trans_ne ENNReal.ofReal_ne_top)

theorem one13 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.fn47 (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.fn47 (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.fn47 (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.fintypeImpTagImpTag b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [NSFn4.option_eq_gt_elim4 ρ, NSFn4.option_eq_gt_elim4 ρ, ← Real.rpow_add' (NSFn4.zero_le39 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_low_eq, ← ρ.rel_low_eq, NSFn4.low_option_eq_gt] at hrel
  rw [← NSFn4.low_eq]
  exact (NSFn4.relEqRel ρ.M).aux44.le41 (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.rel_low_eq a b).trans_ne ENNReal.ofReal_ne_top)

private def eqRelEqEqPairEq : NSFn4.RelImp E (ρ.Sub Unit) where
  __ := NSFn4.relEqRel ρ.M
  U := ρ.U
  K := ρ.K
  monotone10 := ρ.monotone10
  monotone4 := ρ.monotone4
  pair ξ ζ c d := (ρ.rel_eq2 _ _).trans (by rw [h.oneOne_eq2])
  fieldOne ξ field47 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.fieldOne ρ ξ field47 c c' hθ b
  one13 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.one13 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := NSFn4.rel_comp_low_eq h.struct ρ c (fun _ : Unit => u) b
    simp only [ZeroImpSubUnitImp.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    NSFn4.rel_low_eq_rel (NSFn4.pull_eqGt_eq_one h.struct c) ρ (ρ.pull (NSFn4.eqGtOneAdd_le_add_leftTheorem E c) (NSFn4.eqGtOneAdd_le_add_leftTheorem E c)) u₀ u₁ u k b i hi

private def eqRelEqEq : NSFn4.RelImp E (ρ.Sub Unit)ᵒᵈ where
  __ := (NSFn4.relEqRel ρ.M).aux44
  U t := OrderDual.toDual (ρ.K t.sub6)
  K t := OrderDual.toDual (ρ.U t.sub6)
  monotone10 _ _ h := ρ.monotone4 ⟨h.1.symm, neg_le_neg h.2⟩
  monotone4 _ _ h := ρ.monotone10 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_eq2 _ _).trans (by rw [Tag.sub6, Tag.sub6, h.oneOne_eq2, norm_sub_rev]; congr 2; ring)
  fieldOne ξ field47 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.one13 ρ ξ field47 (-c) (-c') hθ (Tag.sub6 ∘ b)).trans (ρ.monotone4 ⟨rfl, by simp only [Tag.sub6]; linarith⟩)
  one13 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.fieldOne ρ ζ ζ' (-d) (-d') hθ (Tag.sub6 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := NSFn4.rel_low_comp_eq h.struct ρ (-c) (Tag.sub6 ∘ b) (fun _ : Unit => u.sub6)
    simp only [ZeroImpSubUnitImp.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← NSFn4.sub_eq_sub4] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := NSFn4.rel_eq_rel4 (NSFn4.pull_eqGt_eq_one h.struct (-c)) ρ (ρ.pull (NSFn4.eqGtOneAdd_le_add_leftTheorem E (-c)) (NSFn4.eqGtOneAdd_le_add_leftTheorem E (-c)))
      u₀.sub6 u₁.sub6 u.sub6 k.sub6 (Tag.sub6 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, NSFn4.sub_eq_sub4]
    exact this

theorem tendsto_eq_gt_rel2 (ξ field47 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨field47, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨field47, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • field47, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.eqRelEqEqPairEq ρ).tendsto_eq_gt_rel_zero_sub_field ξ field47 c c' hθ ⟨_, _, b, rfl⟩

theorem le_low_add_sub (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.eqRelEqEqPairEq ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem add_sub_add_le (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : NSFn4.Pred65 (h.eqRelEqEq ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.sub6 ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.eqRelEqEq ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end FintypeImpTagImpTag
end CoreLib.Networks

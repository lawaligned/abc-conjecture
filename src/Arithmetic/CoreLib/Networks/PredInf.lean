module

public import Arithmetic.CoreLib.Networks.DimOfEqGtAux

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSAux4
open LatticeSystem.Sub ZeroImpSubUnitImp

variable {C R : Type} {r r' : FintypeImpTagNamespace C R} {ρ : ZeroImpSubUnitImp r} {ρ' : ZeroImpSubUnitImp r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def Pred26 (k₀ : Tag R) (W : Zero3 ρ.M A B) (W' : Zero3 ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', Struct58 ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_unit_eq_gt_eq (ρ : ZeroImpSubUnitImp r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (low_le_low_le ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : Zero3 ρ.M A B} {W' : Zero3 ρ'.M A' B'}

namespace Pred26

theorem dimOf_eq_dimOf3 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : Pred26 k₀ W W' ι S S') (h₀ : Pred26 k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', x2, rfl⟩ := h₀
  rw [W.field131 ι _ _ h₁ h₂ h₃ h₄, W'.field131 ι _ _ h₁' h₂' h₃' x2,
    Struct58.rel_eq_rel12 (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem aux20 {S S' T T'} (h : Pred26 k₀ W W' ι S S') (h₀ : Pred26 k₀ W W' ι T T') : Pred26 k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', x2, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.fintypeSubPow ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' x2, W'.fintypeSubPow ι _ _ h₁' h₂' h₃' x2⟩

theorem aux41 {S S' T T'} (h : Pred26 k₀ W W' ι S S') (h₀ : Pred26 k₀ W W' ι T T') : Pred26 k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', x2, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.field130 ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.field130 ι _ _ h₁' h₂' h₃' x2⟩
end Pred26

structure EqEq (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace EqEq
variable {c₀ : Tag C} (L : EqEq c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : Pred26 k₀ W W' ι S S') : Pred26 k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low_unit_eq_gt_eq, low_unit_eq_gt_eq, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((map_le_map2 t h₂).trans (pow_map_le_pow t A)) (pow_le_pow6 L.le),
    W.fintypeMatrixSubPowLe t X h₁ h₂⟩, le_sup_right, sup_le ((map_le_map2 t h₂').trans (pow_map_le_pow t A')) (pow_le_pow6 L.le'),
    W'.fintypeMatrixSubPowLe t X' h₁' h₂'⟩

theorem pred_unit_top : Pred26 k₀ W W' Unit ⊤ ⊤ := by
  have hc := Struct58.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : FintypeImpTagNamespace C R} (σ : ZeroImpSubUnitImp s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [eqGt_eq_top2, inf_top_eq, LatticeSystem.Sub.map_one_matrix_eq, low_unit_eq_gt_eq, pow_unit_eq2, e, one_matrix_eq_eq, eqGt_one_matrix_eq_gt_eq_pow] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(pow_unit_eq2 B).le.trans L.le, (pow_unit_eq2 A).ge, (congrArg _ (pow_unit_eq2 A).symm).trans (W.fintypeReadPow _)⟩,
    (pow_unit_eq2 B').le.trans L.le', (pow_unit_eq2 A').ge, (congrArg _ (pow_unit_eq2 A').symm).trans (W'.fintypeReadPow _)⟩

theorem bot_bot (ι : Type) [Fintype ι] : Pred26 k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.pred_unit_top
  have e : ∀ (M : LatticeSystem.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (map_le_iff_le.2 (pullback_zero_matrix_eq _).ge)
  rwa [e, e] at h

theorem pred_sup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, Pred26 k₀ W W' ι (S j) (S' j)) : Pred26 k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.bot_bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).aux20 ih

theorem fn86 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, Pred26 k₀ W W' Unit (U i) (U' i)) : Pred26 k₀ W W' μ (fn86 q U) (fn86 q U') :=
  L.pred_sup univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : Pred26 k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.fn86 (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.pred_unit_top
  rwa [one_matrix_eq_eq, one_matrix_eq_eq, eqGt_one_matrix_eq_gt_eq_pow, eqGt_one_matrix_eq_gt_eq_pow, pow_top_sub_unit_eq_top, pow_top_sub_unit_eq_top] at h

theorem pullback (t : Matrix κ ι ℚ) {T T'} (h : Pred26 k₀ W W' κ T T') : Pred26 k₀ W W' ι (T.pullback t) (T'.pullback t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.field131 ι _ _ (pow_le_pow6 L.le) le_rfl h₁ h₂, e]; exact W.N.rel2 le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.field131 ι _ _ (pow_le_pow6 L.le') le_rfl h₁' h₂', e']; exact W'.N.rel2 le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', x2, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (map_le_iff_le.1 ((pow_map_le_pow t B).trans h₃)), inf_le_left, W.fintypeMatrixSub3 t Y h₃ h₄⟩,
    le_inf h₁' (map_le_iff_le.1 ((pow_map_le_pow t B').trans h₃')), inf_le_left, W'.fintypeMatrixSub3 t Y' h₃' x2⟩

theorem pred_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, Pred26 k₀ W W' ι (S j) (S' j)) : Pred26 k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).aux41 ih

theorem eqGt15 (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, Pred26 k₀ W W' Unit (K k) (K' k)) : Pred26 k₀ W W' μ (eqGt15 p K) (eqGt15 p K') :=
  L.pred_inf univ fun k => L.pullback _ (h k)

theorem fn169 {S S' T T'} (hS : Pred26 k₀ W W' ι S S') (hT : Pred26 k₀ W W' κ T T') :
    Pred26 k₀ W W' (ι × κ) (S.fn169 T) (S'.fn169 T') := by
  rw [eq_left_right, eq_left_right]
  exact (L.pred_inf univ fun _ => L.pullback _ hS).aux41 (L.pred_inf univ fun _ => L.pullback _ hT)

theorem dimOf_eq_dimOf3 {S S'} (h : Pred26 k₀ W W' ι S S') : FinSystem.dimOf S = FinSystem.dimOf S' := by
  rw [FinSystem.dimOf, FinSystem.dimOf, h.dimOf_eq_dimOf3 L.hN (L.bot_bot ι)]

theorem fn112 {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', Pred26 k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : AbsSumFintype 𝒰 ι S) :
    ∃ S', Pred26 k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = Networks.fn86 q U') ∨ ∃ p, S' = Networks.eqGt15 p U') := by
  obtain ⟨κ, _, U, hU, x3⟩ := mem_or_eq_top hS
  have : ∀ k, ∃ U', Pred26 k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.pred_unit_top, ht⟩
    · exact ⟨⊥, h ▸ L.bot_bot Unit, hb⟩
  choose U' hU' hQ using this
  rcases x3 with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.fn86 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.eqGt15 p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end EqEq

theorem le_zero_and_zero (ρ : ZeroImpSubUnitImp r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.zero3 k₀ γ c b ∧ ρ.zero3 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.isGLB_abs_exists_ge_zero_eq_sub k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.isGLB_abs_exists_ge_zero_eq_sub k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem EqEq.zero3 {γ : ℝ → C} {c : ℝ} (L : EqEq ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    Pred26 k₀ W W' Unit (W.read Unit (ρ.zero3 k₀ γ c b)) (W'.read Unit (ρ'.zero3 k₀ γ c b)) := by
  refine ⟨_, _, ρ.struct_unit_eq_gt_unit_zero ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [pow_unit_eq2]
  · rw [L.hB]; exact (le_zero_and_zero ρ k₀ γ c b).1
  · rw [L.hA]; exact (le_zero_and_zero ρ k₀ γ c b).2
  · rw [L.hB']; exact (le_zero_and_zero ρ' k₀ γ c b).1
  · rw [L.hA']; exact (le_zero_and_zero ρ' k₀ γ c b).2

end CoreLib.Networks.NSAux4

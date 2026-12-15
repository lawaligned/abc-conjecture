module

public import Arithmetic.CoreLib.Networks.CardLeEqGt
public import Arithmetic.CoreLib.Networks.RescaleByOneDiv
public import Arithmetic.CoreLib.Networks.NonemptyZeroImp3
import Arithmetic.CoreLib.Networks.RelToRealVariable
import Arithmetic.CoreLib.Networks.EqGtEqExp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

def eqGtZero {C : Type} (r : FintypeImpTagNamespace C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open NSStruct5 in
theorem eqGt_mul_eqGt_le {C C' : Type} {r : FintypeImpTagNamespace C Unit} {r' : FintypeImpTagNamespace C' Unit} {r₂ : FintypeImpTagNamespace (C × C') Unit} {c₀ : C} {arg71 : C'}
    (h₀ : r.one_one ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.one_one ⟨(), 0⟩ ⟨arg71, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    eqGtZero r c₀ a v * eqGtZero r' arg71 a' v' ≤ eqGtZero r₂ (c₀, arg71) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.nonempty_zeroImp5
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨arg71, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [eq_gt_eq_gt_one_eq_card, h₀, mul_one]
  have h6 : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [eq_gt_eq_gt_one_eq_card, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : relToRealVariable ω.M.toLatticeSystemRelFintypeSubImp (.pow (ρ × ρ') (ω.K k)) (oneMulKroneckerMap ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [oneMulKroneckerMap, relTo_tow924590_pow_eq, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (oneMulKroneckerMap ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    rel_pow_ne ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      relToRealVariable ω.M.toLatticeSystemRelFintypeSubImp (.pow (ρ × ρ') (ω.K k)) (oneMulKroneckerMap ω k a v a' v' ⊓ oneMulKroneckerMap ω k e 1 a' v') =
        eqGtZero r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [relTo_eq_relTo_add (T := oneMulKroneckerMap ω k a v a' v' ⊔ oneMulKroneckerMap ω k e 1 a' v') (by rw [oneMul_eq_oneMul_elim]; exact fin _ _ _ _)
      (pow_le_oneMul ..) (pow_le_oneMul ..) le_sup_left le_sup_right, oneMul_eq_oneMul_elim, len, len, len, he, eqGtZero]
    ring
  have four := relTo_add_relTo_sub (pow_le_oneMul ω k a v a' v') (pow_le_oneMul ω k a v e' 1) (pow_le_oneMul ω k e 1 a' v')
    (pow_le_oneMul ω k e 1 e' 1) (by rw [oneMul_eq_oneMul_elim_fromCols, oneMul_eq_oneMul_elim_fromCols, oneMul_eq_oneMul_elim]; exact fin _ _ _ _)
  rw [oneMul_eq_oneMul_elim_fromCols, oneMul_eq_oneMul_elim_fromCols, meet, meet, meet, h6] at four
  have unit : oneMulKroneckerMap (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      fn46 ω k (fun _ : ρ × ρ' => ⟨(c₀, arg71), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [oneMulKroneckerMap, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have h8 := len e 1 e' 1
  rw [unit, relTo_tow924590_pow_eq, he, h6] at h8
  rw [unit, oneMulKroneckerMap, relTo_tow924590_pow_eq_gt_add_eq, h8] at four
  rw [eqGtZero.eq_1 r', eqGtZero.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.Pred35) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem mul12 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, LabelledNetwork (𝒜 σ)}
    {c₀ : C} {r : FintypeImpTagNamespace C Unit}, NSStruct5.Struct35 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * eqGtZero r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, eqGtZero] using W.mul_eq_gt_zero hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.eq449 hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have h6 := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at h6
    simp only [Tag.mul] at square
    rw [h6, NNReal.coe_mul, ← sq] at square
    have termPredEval := eqGt_mul_eqGt_le W.oneOne_eq2 W.oneOne_eq2 mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem eqGt_le_eq_gt {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {c₀ : C}
    {r : FintypeImpTagNamespace C Unit} (W : NSStruct5.Struct35 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    eqGtZero r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / eqGtZero r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact mul12 hF h0 h1 k W a v
end powers

theorem eq_gt_zero_elim {F : Flat} (hF : F.Pred35) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} (hu : ExistsLeDef (𝒱 : Filter S) u)
    (hb : ExistsMemIoc F (𝒱 : Filter S) u fun (_ : Unit) σ => LabelledNetwork.eqEq8 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).EqvEqEqLabelledNetwork) {r : FintypeImpTagNamespace C Unit}
    (hr : FintypeImpTag5 F (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) 1 (rescaleByOneDiv u)
      (fun _ z => LabelledNetwork.eqEq8 (𝒜 z.2)) r) (hc : ∀ c, r.FintypeImpTag3 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : NSStruct5.Struct35 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := NSStruct5.eq_gt_elim_eq r ⟨(), 0⟩ hc a v h0
    rw [W.eq_gt_eq_exp hF _ a v c, NSStruct5.eq_gt_eq_gt_one_eq_card, W.oneOne_eq2] at h
    linarith
  ·
    have bound : eqGtZero r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (eqGt_le_eq_gt hF hl.1 hl.2 W _ v).trans_eq (W.eq_gt_eq_exp hF _ a v (l * c))
    rw [eqGtZero, W.eq_gt_eq_exp hF _ a v c] at bound
    linarith

end CoreLib.Networks

module

public import Arithmetic.CoreLib.Networks.CardLeEqGt
public import Arithmetic.CoreLib.Networks.RescaleByOneDiv
import Arithmetic.CoreLib.Networks.RescaleByEqRescaleByMul

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSStruct5

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {t : R → ∀ σ, LabelledNetwork (𝒜 σ)} {r r' : FintypeImpTagNamespace C R}

theorem eq279 [𝒰.NeBot] (h : FintypeImpTag5 F 𝒰 s u t r) (h' : FintypeImpTag5 F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem fintypeImp19 [𝒰.NeBot] (h : FintypeImpTag5 F 𝒰 s u t r) (h' : FintypeImpTag5 F 𝒰 s u t r') (h'' : FintypeImpTag5 F 𝒰 s' u t r') :
    FintypeImpTag5 F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [eq279 h h']
  exact h'' b a m
end unique

attribute [local irreducible] FintypeImpTag5

structure Struct35 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, LabelledNetwork (𝒜 σ)) (c₀ : C) (r : FintypeImpTagNamespace C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  field23 : ExistsLeDef (𝒱 : Filter S) u
  eqGtEqGt3 : ExistsMemIoc F (𝒱 : Filter S) u fun (_ : Unit) σ => LabelledNetwork.eqEq8 (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).EqvEqEqLabelledNetwork
  fintypeImpEqGt : FintypeImpTag5 F (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) 1 (rescaleByOneDiv u)
    (fun _ z => LabelledNetwork.eqEq8 (𝒜 z.2)) r

section fn156
variable {A B : Type} [Fintype A] [Fintype B]

theorem eqEq_field_eq_zero : (LabelledNetwork.eqEq8 A).field23 = 0 := by simp [LabelledNetwork.field23, LabelledNetwork.eqEq8]

theorem rescaleBy_eqvEq2 {e : LabelledNetwork A} (h : e.EqvEqEqLabelledNetwork) {t : ℝ} (ht : 0 ≤ t) : (e.rescaleBy t).EqvEqEqLabelledNetwork :=
  ⟨(h.1.rescaleBy ht).trans (LabelledNetwork.rescaleBy_eqvEq2 t).1, (LabelledNetwork.rescaleBy_eqvEq2 t).2.trans (h.2.rescaleBy ht)⟩

theorem mul_eqvEq {e : LabelledNetwork A} {e' : LabelledNetwork B} (h : e.EqvEqEqLabelledNetwork) (h' : e'.EqvEqEqLabelledNetwork) : (e.mul e').EqvEqEqLabelledNetwork :=
  ⟨(h.1.mul h'.1).trans LabelledNetwork.mul_eqvEq.1, LabelledNetwork.mul_eqvEq.2.trans (h.2.mul h'.2)⟩

theorem paired_one_eqEq_one (F : Flat) [Nonempty A] {e : LabelledNetwork A} (h : e.EqvEqEqLabelledNetwork) :
    (paired 1 (LabelledNetwork.eqEq8 A) e).ex F 1 = 1 :=
  (le_antisymm ((paired2 (.aux37 _) h.1).le257 F one_pos) ((paired2 (.aux37 _) h.2).le257 F one_pos)).trans
    (paired_eqEq_eq_one F zero_le_one 1)
end fn156

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {c₀ : C} {r : FintypeImpTagNamespace C Unit}

theorem fintypeImp_and_struct (hF : F.Pred35) (hu : ExistsLeDef (𝒱 : Filter S) u)
    (hb : ExistsMemIoc F (𝒱 : Filter S) u fun (_ : Unit) σ => LabelledNetwork.eqEq8 (𝒜 σ)) : ∃ r : FintypeImpTagNamespace C Unit, r.Struct55 ∧
      ∀ s > (0 : ℝ), FintypeImpTag5 F (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) s (rescaleByOneDiv u)
        (fun _ z => LabelledNetwork.eqEq8 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := struct_and_gt_zero hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => eqEq_field_eq_zero.le⟩) hb
  exact ⟨r, hr, fun s hs => FintypeImpTag5.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.aux37 _, .aux37 _⟩)
    fun _ => Eventually.of_forall fun _ => LabelledNetwork.rescaleBy_eqvEq2 _⟩

namespace Struct35
variable (hF : F.Pred35) (W : Struct35 F 𝒱 u c₀ r)
include W

include hF in
theorem fintypeImp_eq_gt_hyperfilterDef {s : ℝ} (hs : 0 < s) : FintypeImpTag5 F (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) s
    (rescaleByOneDiv u) (fun _ z => LabelledNetwork.eqEq8 (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := fintypeImp_and_struct hF W.field23 W.eqGtEqGt3
  exact fintypeImp19 W.fintypeImpEqGt (h 1 one_pos) (h s hs)

include hF in
theorem eq_gt_eq_exp {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', struct, h⟩ := fintypeImp_and_struct hF W.field23 W.eqGtEqGt3
  rw [eq279 W.fintypeImpEqGt (h 1 one_pos), eq279 W.fintypeImpEqGt (h 1 one_pos), ← struct.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem nonempty7 : ∀ᶠ z in (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  filter_iff_filter.2 (Eventually.of_forall fun _ => W.nonempty)

theorem rescaleBy_eqvEq : ∀ᶠ z in (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)), (rescaleByOneDiv u c₀ z).EqvEqEqLabelledNetwork :=
  filter_iff_filter.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => rescaleBy_eqvEq2 h (by positivity))

theorem oneOne_eq2 : r.one_one ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.fintypeImpEqGt.one_one F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.rescaleBy_eqvEq, W.nonempty7] with z hz hA
  exact (paired_one_eqEq_one F hz).symm

include hF in
theorem mul_eq_gt_zero {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := card_le_eq_gt F W.nonempty7 W.field23.tendstoEq_eq_gt_hyperfilterDef W.rescaleBy_eqvEq h0 h1 (W.fintypeImp_eq_gt_hyperfilterDef hF h0)
    W.fintypeImpEqGt a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun x2 => hi (Matrix.one_apply_ne x2)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem eq449 : ∃ r₂ : FintypeImpTagNamespace (C × C) Unit,
    Struct35 F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have field23 : ExistsLeDef (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.field23 c.1
    obtain ⟨B', hB'⟩ := W.field23 c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (LabelledNetwork.mul_field_eq_max ..).trans_le (max_le_max h.1 h.2)⟩
  have eqGtEqGt3 : ExistsMemIoc F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => LabelledNetwork.eqEq8 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.eqGtEqGt3 c.1 ()
    obtain ⟨B', hB'⟩ := W.eqGtEqGt3 c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (Network.zero_le14 ..) ((Network.zero_le14 ..).trans h.1))
    rw [← paired_mul_eq_paired_mul_paired, NSAuxEq.mul_rescaleBy_eq_rescaleBy_mul_rescaleBy]
    exact (paired2 ((LabelledNetwork.rescaleBy_eqvEq2 η).1.trans (mul_eqvEq (LabelledNetwork.rescaleBy_eqvEq2 η) (LabelledNetwork.rescaleBy_eqvEq2 η)).2)
      (.aux37 _)).le257 F one_pos
  obtain ⟨r₂, -, h₂⟩ := fintypeImp_and_struct hF field23 eqGtEqGt3
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, field23, eqGtEqGt3, W.plain.mono fun _ h => mul_eqvEq h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have tendstoEq_eq_gt_hyperfilterDef : TendstoEqGt (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => LabelledNetwork.eqEq8 (𝒜 z.2) := fun _ => by simpa only [eqEq_field_eq_zero] using tendsto_const_nhds
  have pulled : FintypeImpTag5 F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (rescaleByOneDiv u c.1 z).mul (rescaleByOneDiv u c.2 z))
      (fun (_ : Unit × Unit) z => (LabelledNetwork.eqEq8 (𝒜 z.2)).mul (LabelledNetwork.eqEq8 (𝒜 z.2)))
      (r₂.pull (Tag.eq30 id) (Tag.eq30 fun _ => ())) := by
    refine FintypeImpTag5.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨LabelledNetwork.mul_eqvEq.2, LabelledNetwork.mul_eqvEq.1⟩
    rw [rescaleByOneDiv, rescaleByOneDiv, ← NSAuxEq.mul_rescaleBy_eq_rescaleBy_mul_rescaleBy]
    exact ⟨.aux37 _, .aux37 _⟩
  have product := FintypeImpTag5.mul F one_pos W.fintypeImpEqGt W.fintypeImpEqGt pulled
    W.field23.tendstoEq_eq_gt_hyperfilterDef tendstoEq_eq_gt_hyperfilterDef W.field23.tendstoEq_eq_gt_hyperfilterDef tendstoEq_eq_gt_hyperfilterDef (W.nonempty7.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end Struct35

end CoreLib.Networks.NSStruct5

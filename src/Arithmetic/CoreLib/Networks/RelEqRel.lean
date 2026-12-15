module

public import Arithmetic.CoreLib.Networks.ZeroImpSubUnitImp
import Arithmetic.CoreLib.Networks.SingleLeOneOne
import Arithmetic.CoreLib.Networks.RelEqRel2
import Arithmetic.CoreLib.Networks.RelEqMulRel
import Arithmetic.CoreLib.Networks.TendstoEqGtRelInfEqGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

namespace FintypeImpMatrix
variable {C R : Type} [Preorder C] [Preorder R] (r : FintypeImpMatrix C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem aux2 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := NSRelEqRel.aux2 r b a m e f
theorem le_sum_oneOne (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.one_one (b k) (a i) := NSRelEqRel.le_sum_oneOne r b a m
theorem aux232 {S : Type} (𝒰 : Ultrafilter S) (r : S → FintypeImpMatrix C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).one_one b a ≤ B) :
    ∃ r' : FintypeImpMatrix C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := NSRelEqRel.aux232 𝒰 r h
end FintypeImpMatrix

theorem FintypeImpMatrix.Struct55.aux27 {C R : Type} {r : FintypeImpTagNamespace C R} (h : r.Struct55) : r.aux27.Struct55 := by
  have sub_eq_sub4 : ∀ {T ι : Type} (c : ℝ) (a : ι → Tag T), Tag.sub6 ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.sub6 ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.eq_sub_comp_sub_comp_transpose, r.eq_sub_comp_sub_comp_transpose, sub_eq_sub4, h.row, neg_neg]
  · rw [r.eq_sub_comp_sub_comp_transpose, r.eq_sub_comp_sub_comp_transpose, sub_eq_sub4, h.col]

section len
variable (M : LatticeSystemStrictFintypeSubRel.{0} ℚ) {ι : Type} [Fintype ι]

structure Zero3 (A B : M.toLatticeSystem.Sub Unit) where
  N : FinSystem.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toLatticeSystem.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  field131 : ∀ (ι : Type) [Fintype ι] (S T : M.toLatticeSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  fintypeReadPow : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  fintypeReadPowEqBot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  fintypeSubPow : ∀ (ι : Type) [Fintype ι] (S T : M.toLatticeSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  field130 : ∀ (ι : Type) [Fintype ι] (S T : M.toLatticeSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  fintypeMatrixSubPowLe : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toLatticeSystem.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  fintypeMatrixSub3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toLatticeSystem.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.pullback t) = (read κ T).pullback t

open NSRelEqRel in
theorem aux440 (A B : M.toLatticeSystem.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) : Nonempty (Zero3 M A B) :=
  ⟨{ N := M.fn148 A B h hfin
     read ι _ := fn70 h hfin ι
     surj _ _ S := ⟨fn216 S, pow_le8 S, le_pow22 S, eq537 S⟩
     field131 _ _ S T hS hS' hT hT' := by rw [rel_eq_rel14, eq390 hS hS', eq390 hT hT']
     fintypeReadPow _ _ := eq262 top_sub_eq_pow
     fintypeReadPowEqBot _ _ := eq262 bot_sub_eq_pow
     fintypeSubPow _ _ S T hS hS' hT hT' := eq262 (by rw [eq435, eq390 hS hS', eq390 hT hT'])
     field130 _ _ S T hS hS' hT hT' := eq262 (by rw [eq476, eq390 hS hS', eq390 hT hT'])
     fintypeMatrixSubPowLe t S hS hS' := eq262 (by rw [map_eq_map11, eq390 hS hS'])
     fintypeMatrixSub3 t T hT hT' := eq262 (by rw [eq230, eq390 hT hT', inf_comm]) }⟩
end len

namespace ZeroImpSubUnitImp
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FintypeImpMatrix C R} (ρ : ZeroImpSubUnitImp r)
  {ι κ μ ν arg48 : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype arg48]

theorem rel_low_eq (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.fn47 b a) :=
  (NSRelEqRel.rel_low_eq ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem rel_eq2 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.one_one b a) :=
  (NSRelEqRel.rel_eq2 ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem Struct58.rel_eq_rel12 {ρ : ZeroImpSubUnitImp r} {ρ' : ZeroImpSubUnitImp r'} {b₀ : arg48 → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : Struct58 ρ ρ' b₀ ι A A') (hB : Struct58 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  NSRelEqRel.rel_eq_mul_rel hN hA hB
end ZeroImpSubUnitImp

namespace ZeroImpSubUnitImp
variable {C R : Type} {r r' : FintypeImpTagNamespace C R} (ρ : ZeroImpSubUnitImp r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_low {u u₀ : C} (h : r.FintypeImpTag3 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := NSRelEqRel.le_low ρ h c b
theorem le180 {τ t₀ : R} (h : r.FintypeImpTag4 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := NSRelEqRel.le180 ρ h c a
theorem isGLB_abs_exists_ge_zero_eq_sub (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.zero3 k₀ γ c b) := NSRelEqRel.isGLB_abs_exists_ge_zero_eq_sub ρ k₀ γ c b
theorem mem_zero_le_and_rel_inf_eq (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.zero3 k₀ γ c b) ≤ ε := NSRelEqRel.mem_zero_le_and_rel_inf_eq ρ k₀ γ c b hε
theorem zero_le_zero8 (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.zero3 k₀ γ c b ≤ ρ.zero3 k₀ γ c' b' := NSRelEqRel.zero_le_zero8 ρ k₀ γ hc hb
theorem isGLB_abs_exists_lt_eq_zero (h : r.Struct55) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.zero3 k₀ γ c b'} (ρ.zero3 k₀ γ c b) := NSRelEqRel.isGLB_abs_exists_lt_eq_zero ρ k₀ γ c b h
theorem struct_unit_eq_gt_unit_zero (ρ' : ZeroImpSubUnitImp r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    Struct58 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.zero3 k₀ γ c b) (ρ'.zero3 k₀ γ c b) := NSRelEqRel.struct_unit_eq_gt_unit_zero ρ k₀ γ c b ρ'
end ZeroImpSubUnitImp
end CoreLib.Networks

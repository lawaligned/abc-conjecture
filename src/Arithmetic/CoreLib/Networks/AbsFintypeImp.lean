module

public import Arithmetic.CoreLib.Networks.MapPowMapPow

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSRelEqRel
open LatticeSystem LatticeSystem.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FintypeImpMatrix C R}
  {ι κ κ' μ ν ν' arg48 : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype arg48]

section one
variable (ρ : ZeroImpSubUnitImp r)

theorem rel_low_eq (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [ZeroImpSubUnitImp.high, ZeroImpSubUnitImp.low, ← eq_gt_one_eq_sup, ← eqGt_eq_gt_one_eq_inf, ρ.rel_eq]
  congr 2
  ext k i
  simp [mul_apply]

theorem rel_eq2 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := rel_low_eq ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [ZeroImpSubUnitImp.high, ZeroImpSubUnitImp.low, one] using h

theorem rel_eq_rel_add2 {M : LatticeSystemRelFintypeSubImp.{0} ℚ} (X P P' : M.toLatticeSystem.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.fintypeSubRelEqRel, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.fintypeSubRelEqRel, M.fintypeSubRelEqRel]

theorem mul_add_rel_comp (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (fn86 q (ρ.U ∘ a) ⊓ eqGt15 p (ρ.K ∘ b)) (eqGt15 p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, eqGt_fromRows_elim_eq_eqGt, rel_eq_rel_add2]

theorem low_pow_pullback_eq (b₀ : arg48 → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).pullback m = eqGt15 (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × arg48 → arg48)) :=
  inf_pow_pullback_eq m _
end one

variable (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r') (b₀ : arg48 → R)

inductive AbsFintypeImp : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      AbsFintypeImp (fn86 q (ρ.U ∘ a) ⊓ eqGt15 p (ρ.K ∘ b)) (fn86 q (ρ'.U ∘ a) ⊓ eqGt15 p (ρ'.K ∘ b))

inductive Pred14 : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : AbsFintypeImp ρ ρ' X X') (m : Matrix μ ν ℚ) :
      Pred14 (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem AbsFintypeImp.oplus {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : AbsFintypeImp ρ ρ' X X')
    (h' : AbsFintypeImp ρ ρ' Y Y') : AbsFintypeImp ρ ρ' (X.oplus Y) (X'.oplus Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, fromBlocks_zero_elim_eq_oplus, eqGt_fromBlocks_zero_elim, oplus_eq_oplus2] using
    AbsFintypeImp.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem AbsFintypeImp.absFintype_eqGt_comp_eqGt {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : AbsFintypeImp ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    AbsFintypeImp ρ ρ' (X ⊓ eqGt15 p' (ρ.K ∘ b')) (X' ⊓ eqGt15 p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, eqGt_fromRows_elim_eq_eqGt, inf_assoc] using
    AbsFintypeImp.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace Pred14
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem aux20 (hA : Pred14 ρ ρ' b₀ A A') (hB : Pred14 ρ ρ' b₀ B B') : Pred14 ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [oplus_map_fromCols_eq, ← sup_sup_distrib_right] using Pred14.mk (b₀ := b₀) (h.oplus h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : Pred14 ρ ρ' b₀ A A') :
    Pred14 ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.map3, Sub.map_eq_map_mul, sup_assoc, sup_eq_right.2 (pow_map_le_pow t _)] using
    Pred14.mk (b₀ := b₀) h (t * m)

theorem pullback (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : Pred14 ρ ρ' b₀ A A')
    (hB : Pred14 ρ ρ' b₀ B B') : Pred14 ρ ρ' b₀ (A ⊓ B.pullback t) (A' ⊓ B'.pullback t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [map_pow_map_pow, map_pow_map_pow, low_pow_pullback_eq, low_pow_pullback_eq]
  exact .mk ((h.oplus h').absFintype_eqGt_comp_eqGt _ _) _

theorem aux41 (hA : Pred14 ρ ρ' b₀ A A') (hB : Pred14 ρ ρ' b₀ B B') : Pred14 ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [pullback_one_matrix_eq] using hA.pullback 1 hB

theorem low_le_low_le (hA : Pred14 ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end Pred14

theorem AbsFintypeImp.rel_ne6 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : AbsFintypeImp ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (eqGt15 p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (mul_add_rel_comp ρ a b b' q p p').le)

theorem Pred14.rel_ne6 {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : Pred14 ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, low_pow_pullback_eq]
  exact h.rel_ne6 _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem AbsFintypeImp.rel_eq_rel12 {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : AbsFintypeImp ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (eqGt15 p' (ρ'.K ∘ b')) = c * ρ.M.rel X (eqGt15 p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [mul_add_rel_comp, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, mul_add_rel_comp]

theorem Pred14.rel_low_pow_eq {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : Pred14 ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, low_pow_pullback_eq, low_pow_pullback_eq]
  exact h.rel_eq_rel12 hN _ _

theorem Pred14.rel_eq_rel12 {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : Pred14 ρ ρ' b₀ A A') (hB : Pred14 ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.aux20 hB).rel_low_pow_eq hN
  rw [ρ.M.rel_add hB.low_le_low_le.1 le_sup_right, ρ'.M.rel_add hB.low_le_low_le.2 le_sup_right, hB.rel_low_pow_eq hN, mul_add,
    ρ.M.rel_eq_rel8, ρ'.M.rel_eq_rel8] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.rel_ne6)).1 h

end CoreLib.Networks.NSRelEqRel

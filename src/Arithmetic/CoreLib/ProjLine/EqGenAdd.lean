module

public import Arithmetic.CoreLib.ProjLine.Lemmas3
public import Arithmetic.CoreLib.ProjLine.TopSubUnitEq
public import Arithmetic.CoreLib.ModularVal.SpreadLeSpread2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSEqGenAdd
variable {K : Type} [Field K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem smul_eq_smul_mul (c : OppositePair M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_eq_ge_zero_smul, smul_eq_ge_zero_smul, smul_eq_ge_zero_smul, ← mul_smul, Nat.cast_mul]
theorem smul_eq_smul_mul2 (c : OppositePair M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smul_eq_ge_zero, smul_eq_ge_zero, smul_eq_ge_zero, ← mul_smul, Nat.cast_mul]

def ptMatrixTheoremOnePoint (Λ : Struct34 K) (f : ℕ) (s : OnePoint K) (c : OppositePair M) (𝔟 : SatIsSaturatedNamespace M) : M.Sub Unit :=
  𝔟.fn275 (ptMatrix (Λ.fn21 f s)) c

theorem ptMatrix_eq_ptMatrix {f : ℕ} {s : OnePoint K} {c c' : OppositePair M} (𝔟 : SatIsSaturatedNamespace M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    ptMatrixTheoremOnePoint Λ f s c' 𝔟 = ptMatrixTheoremOnePoint Λ f s c 𝔟 := eq325 (ptMatrix_det_ne_zero _) 𝔟 hz hz'

theorem ptMatrix_smul_pow_zero (f : ℕ) (s : OnePoint K) (c : OppositePair M) (𝔟 : SatIsSaturatedNamespace M) :
    ptMatrixTheoremOnePoint Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = ptMatrixTheoremOnePoint Λ f s c 𝔟 :=
  ptMatrix_eq_ptMatrix 𝔟 (by simp [smul_eq_ge_zero_smul]) (by simp [smul_eq_ge_zero])

theorem ptMatrix_add_one_smul (f : ℕ) (s : OnePoint K) (c : OppositePair M) (𝔟 : SatIsSaturatedNamespace M) :
    ptMatrixTheoremOnePoint Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = ptMatrixTheoremOnePoint Λ f s c 𝔟 := by
  rw [ptMatrixTheoremOnePoint, SatIsSaturatedNamespace.pull_ptMatrix_eq_ptMatrix_one, Λ.one_add_one_eq, ptMatrixTheoremOnePoint]

variable [Infinite K]

theorem aux345 (f k : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : ∃ x2 h', Pred36.gen Λ (f + k) x2 h' = Pred36.gen Λ f 𝔟 h ∧
    ∀ s c, ptMatrixTheoremOnePoint Λ (f + k) s (c.smul (Λ.q ^ k)) x2 = ptMatrixTheoremOnePoint Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => ptMatrix_smul_pow_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨x2, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨x2.pull Λ, (x2.pull_eq3 Λ).2.1.2 h', by rw [Pred36.gen_add_one_pull _ h', e], fun s c => ?_⟩
    rw [← e', ← ptMatrix_add_one_smul (f + k) s]
    exact ptMatrix_eq_ptMatrix _ (by rw [smul_eq_smul_mul, pow_succ']) (by rw [smul_eq_smul_mul2, pow_succ'])

def fn216 (Λ : Struct34 K) (M : FinSystem.{0} K) (j : ℕ) : Set (Pred36 Λ M) := {x | ∃ i 𝔟 h, x = Pred36.gen Λ (j + i) 𝔟 h}

theorem mem_absExists3 (j : ℕ) (x : Pred36 Λ M) : x ∈ ModularVal.absExistsZero (fn216 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, imp2⟩ := x.2 _ (half_pos hε)
  obtain ⟨x2, h', e, -⟩ := aux345 (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨Pred36.gen Λ f 𝔟 h, ⟨f, x2, h', e.symm⟩,
    ((Pred36.spread_le_iff_spread x (Pred36.gen Λ f 𝔟 h) _).2 imp2).trans_lt (half_lt_self hε)⟩

private theorem rel_ptMatrix_le_rel (f : ℕ) (s : OnePoint K) (c : OppositePair M) {𝔟 x2 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (h' : x2.BddAboveRangeEq) :
    ModularVal.rel (ptMatrixTheoremOnePoint Λ f s c 𝔟) (ptMatrixTheoremOnePoint Λ f s c x2) ≤ ModularVal.rel (Pred36.gen Λ f 𝔟 h) (Pred36.gen Λ f x2 h') := by
  have le : ptMatrixTheoremOnePoint Λ f s c (𝔟.aux41 x2) ≤ ptMatrixTheoremOnePoint Λ f s c 𝔟 ⊓ ptMatrixTheoremOnePoint Λ f s c x2 :=
    le_inf (SatIsSaturatedNamespace.le242 c (SatIsSaturatedNamespace.le_iff_le7.2 fun _ => inf_le_left)) (SatIsSaturatedNamespace.le242 c (SatIsSaturatedNamespace.le_iff_le7.2 fun _ => inf_le_right))
  have := FinSystem.dimOf_le_dimOf2 le
  rw [ptMatrixTheoremOnePoint, SatIsSaturatedNamespace.dimOf_eq4 (ptMatrix_det_ne_zero _)] at this
  rw [ModularVal.rel, ModularVal.rel, ← Pred36.gen_aux_eq_gen, Pred36.gen_eq3, Pred36.gen_eq3, FinSystem.eq_dimOf, FinSystem.eq_dimOf]
  rw [ptMatrixTheoremOnePoint, SatIsSaturatedNamespace.dimOf_eq4 (ptMatrix_det_ne_zero _), ← ptMatrixTheoremOnePoint]
  linarith

structure EqGenAdd (j : ℕ) (s : OnePoint K) (c : OppositePair M) (F : Pred36 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (Pred36.gen Λ (j + i) 𝔟 h) = ptMatrixTheoremOnePoint Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem sub_unit_eqGen (j : ℕ) (s : OnePoint K) (c : OppositePair M) : ∃ F : Pred36 Λ M →o M.Sub Unit, EqGenAdd j s c F := by
  let P : Pred36 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = Pred36.gen Λ (j + i) 𝔟 h ∧ S = ptMatrixTheoremOnePoint Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ x2 h', Pred36.gen Λ (j + i) 𝔟 h = Pred36.gen Λ (j + (i + k)) x2 h' ∧
      ptMatrixTheoremOnePoint Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = ptMatrixTheoremOnePoint Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) x2 := by
    intro i 𝔟 h k
    obtain ⟨x2, h', e, e'⟩ := aux345 (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨x2, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact ptMatrix_eq_ptMatrix _ (by rw [smul_eq_smul_mul, pow_add, mul_comm]) (by rw [smul_eq_smul_mul2, pow_add, mul_comm])
  refine (ModularVal.imp_eq_and_eq_of_exists (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, x2, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨x3, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact rel_ptMatrix_le_rel _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, imp2⟩ := mem_absExists3 j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, imp2⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [Pred36.gen_eq3, FinSystem.eq_dimOf, ptMatrixTheoremOnePoint, SatIsSaturatedNamespace.dimOf_eq4 (ptMatrix_det_ne_zero _)]

theorem eq515 (j : ℕ) {L : Type*} [ValLattice L] {F G : Pred36 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (eqGtAddOne : ∀ x, val (F x) = val x) (h6 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (Pred36.gen Λ (j + i) 𝔟 h) = G (Pred36.gen Λ (j + i) 𝔟 h)) (x : Pred36 Λ M) : F x = G x :=
  ModularVal.eq194 (mem_absExists3 j) (ModularVal.spread_le_spread5 hF eqGtAddOne) (ModularVal.spread_le_spread5 hG h6)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem eq_gen_const_constBdd_one (f : ℕ) (S : M.Sub Unit) : Pred36.fn274 Λ S = Pred36.gen Λ f (SatIsSaturatedNamespace.const S) (SatIsSaturatedNamespace.const_bddAbove_and_const S).1 :=
  Pred36.ext fun _ => (SatIsSaturatedNamespace.const_eq S _).symm

namespace EqGenAdd
variable {j : ℕ} {s : OnePoint K} {c : OppositePair M} {F : Pred36 Λ M →o M.Sub Unit} (hF : EqGenAdd j s c F)
include hF

theorem spread_le (x y : Pred36 Λ M) : ModularVal.spread (F x) (F y) ≤ ModularVal.spread x y := ModularVal.spread_le_spread5 F.mono hF.val x y

theorem top : F ⊤ = ⊤ := ValLattice.eq_top6 ((hF.val ⊤).trans Pred36.totalOf_eq).ge

theorem bot_bot : F ⊥ = ⊥ := RFiltration.bot_eq_bot4 F hF.val

theorem gen_eq_ptMatrix (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : F (Pred36.gen Λ j 𝔟 h) = ptMatrixTheoremOnePoint Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (ptMatrix_smul_pow_zero j s c 𝔟)

theorem fn274 (S : M.Sub Unit) : F (Pred36.fn274 Λ S) = c.eq50 Unit S := by
  rw [eq_gen_const_constBdd_one j, hF.gen_eq_ptMatrix, ptMatrixTheoremOnePoint, SatIsSaturatedNamespace.const_eq_unit (ptMatrix_det_ne_zero _)]

theorem smul_pow_unit_eq (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).eq50 Unit S = c.eq50 Unit S := by
  rw [← hF.fn274, eq_gen_const_constBdd_one (j + i), hF.gen, ptMatrixTheoremOnePoint, SatIsSaturatedNamespace.const_eq_unit (ptMatrix_det_ne_zero _)]

theorem le194 {A : M.Sub Unit} (hA : RFiltration.Pred37 c.z c.z' A) {x : Pred36 Λ M} (hx : x ≤ Pred36.fn274 Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.fn274 A).trans (c.unit_eq7 hA))
end EqGenAdd

end ProjLine.NSEqGenAdd
end CoreLib

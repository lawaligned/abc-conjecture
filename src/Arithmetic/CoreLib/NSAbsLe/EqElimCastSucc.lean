module

public import Arithmetic.CoreLib.NSAbsLe.ProdOneAuxEqDimOf
public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSAbsLe
open GlobalSystem LatticeSystem.Sub Matrix
open MetricCone (inner_ inner__eq_inner_)
variable {A : GlobalSystem} (d : DegreeFn A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem prodOne_aux_fromCols_smul_mul_le_prodOne {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.Struct70 S) (hV : A.Struct70 V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : AbsLeDef g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.prodOneSubDimOf (aux51 S V) (fromCols t (x • (t * g))) ≤ d.prodOneSubDimOf S t + FinSystem.dimOf V * Real.log |(x : ℝ)| +
      4 * mulLogMul (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (LatticeSystem.Sub.map_eq_map_mul t g V).ge.trans (map_le_map2 t h)
  have add := aux18 d hS (struct_aux2 hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [absLe_one_matrix_one k i, hg k i])
    (by rw [oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, pullback_zero_matrix_eq]; exact le_top)
    (by rw [oplus_map_fromCols_eq, sup_eq_left.2 le])
  have raise := fn64 d hS hV le hx
  have := monotone_mulLog (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem prodOne_aux_eq_prodOne (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.Struct70 S) (t : Matrix κ ι' ℚ) :
    d.prodOneSubDimOf (aux21 e S) t = d.prodOneSubDimOf S (t.submatrix id e) := by
  rw [← d.prodOne_aux_submatrix_symm e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def eqElimCastSucc (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev tower2 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := ProjLine.boxProd fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem prodOne_tower2_zero_row (hU : A.Struct70 (U 0)) (hr : r 0 ≠ 0) :
    d.prodOneSubDimOf (tower2 U 0) (row r 0) = FinSystem.dimOf (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : tower2 U 0 = aux21 (Equiv.ofUnique Unit (Fin 1)) (U 0) := eq213 fun y => by
    rw [mem_boxProd_one_iff_eq_gt_mem, mem_aux_one_iff_mem, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, prodOne_aux_eq_prodOne d _ hU, e₂, d.prodOne_smul_eq_prodOne hU _ hr, d.prodOne_one_matrix_eq hU, LatticeSystem.Sub.map_one_matrix_eq, zero_add]

theorem prodOne_tower2_add_one (hU : ∀ i, A.Struct70 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.prodOneSubDimOf (tower2 U (n + 1)) (row r (n + 1)) ≤ d.prodOneSubDimOf (tower2 U n) (row r n) +
      FinSystem.dimOf (U (n + 1)) * Real.log |(x : ℝ)| + 4 * mulLogMul (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.Struct70 (tower2 U n) := struct_boxProd2 fun _ => hU _
  have e₁ : tower2 U (n + 1) = aux21 (eqElimCastSucc (n + 1)) (aux51 (tower2 U n) (U (n + 1))) := eq213 fun y => by
    rw [mem_boxProd_one_iff_eq_gt_mem, mem_aux_one_iff_mem, mem_oplus_one_iff_eq_gt_inl, mem_boxProd_one_iff_eq_gt_mem, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (eqElimCastSucc (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, eqElimCastSucc, g, mul_apply, hr]
  have hg : AbsLeDef g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ tower2 U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_boxProd_one_iff_eq_gt_mem.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => actOn A.M.W g u j) = u := by ext; simp [actOn_eq_sum_smul, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => actOn A.M.W g u j) = 0 := by ext; simp [actOn_eq_sum_smul, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := prodOne_aux_fromCols_smul_mul_le_prodOne d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← prodOne_aux_eq_prodOne d _ (struct_aux2 hT (hU _)), ← e₁] at this

theorem prodOne_tower2_row_le (hU : ∀ i, A.Struct70 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.prodOneSubDimOf (tower2 U n) (row r n) ≤ FinSystem.dimOf (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FinSystem.dimOf (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * mulLogMul (2 * n + 1)) := by
  induction n with
  | zero => simp [prodOne_tower2_zero_row d (hU 0) hr₀]
  | succ n ih =>
    have step := prodOne_tower2_add_one d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (monotone_mulLog (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem sum_mem_range_mul_dimOf_step {z : A.M.F} {R : ℕ} (hz : ProjLine.IntegralIn z R) :
    ∑ i ∈ Finset.range (2 * R), FinSystem.dimOf (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.average := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have eqGt8 := RFiltration.inner__eq_sub_mul R.cast_nonneg hz.2.1 high (RFiltration.const 1)
  have eqGt21 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => inner_ (RFiltration.indic (z.step a)) (RFiltration.const 1))
    fun k _ => RFiltration.intervalIntegrable_eq_gt_inner_ _ _ _ _
  have fn256 : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), inner_ (RFiltration.indic (z.step a)) (RFiltration.const 1) =
      FinSystem.dimOf (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => FinSystem.dimOf (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [inner__eq_inner_ _ (RFiltration.const 1), RFiltration.inner__const_eq_mul, RFiltration.indic_average_eq, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, FinSystem.eq_dimOf]
  have mass : totalOf (A.M.Sub Unit) = 1 := A.mass
  simp only [fn256] at eqGt21
  rw [inner__eq_inner_, RFiltration.inner__const_eq_mul, RFiltration.eq163, mass] at eqGt8
  rw [eqGt21, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem mul_one_le_mul (R : ℕ) : (2 * R : ℕ) * (4 * mulLogMul (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : mulLogMul (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [mulLogMul, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem prodOne_boxProd_powSub_le {z : A.M.F} {R : ℕ} (hfin : A.RangeStepFinite z) (hz : ProjLine.IntegralIn z R) (hx : 1 ≤ |x|) :
    d.prodOneSubDimOf (boxProdEqGtStepSub z R) (powSubDef x R) ≤ z.average * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := prodOne_tower2_row_le d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : FinSystem.dimOf (⊤ : A.M.Sub Unit) = 1 := A.mass
  have mul_mul_add := mul_one_le_mul R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, sum_mem_range_mul_dimOf_step hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.prodOneSubDimOf (boxProdEqGtStepSub z R) (powSubDef x R) ≤ _ at this
  linarith

theorem boxProd_map_powSub_sub_unit_eq_top {z : A.M.F} {R : ℕ} (hz : ProjLine.IntegralIn z R) (hx : x ≠ 0) :
    ((boxProdEqGtStepSub z R).map (powSubDef x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), mem_boxProd_one_iff_eq_gt_mem.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_top_sub_one _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [actOn_eq_sum_smul, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [powSubDef, smul_smul, hx]

end NSAbsLe
end CoreLib

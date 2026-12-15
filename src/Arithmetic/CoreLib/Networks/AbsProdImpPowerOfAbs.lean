module

public import Arithmetic.CoreLib.Networks.EqCastSuccSucc
public import Arithmetic.CoreLib.Networks.AbsLeTotalOfOrd
import Arithmetic.CoreLib.Networks.FinProdEqCast
import Arithmetic.CoreLib.Networks.EqHalfPerimeter

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V : Type} {arg77 Wo h6 h8 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (arg77 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h6 v)] [∀ v, Fintype (h8 v)]

theorem ExistsImpZero.fn59 {S : (∀ v, arg77 v × Wo v) → ℚ} {T : (∀ v, h6 v × h8 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : ExistsImpZero S ord h) (hT : ExistsImpZero T ord h') : ExistsImpZero (fn59 S T) ord (h + h') :=
  NSAbsLeTotal.existsImp_add hS hT

theorem ExistsImpZero.fn32 {T : (∀ v, arg77 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : ExistsImpZero T ord h) (n : ℕ) :
    ExistsImpZero (fn32 n T) ord (n * h) :=
  NSAbsLeTotal.existsImp_mul hT n

theorem existsImp7 {T : (∀ v, arg77 v × Wo v) → ℚ} {ord : V → ℕ} (h9 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (arg77 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : ExistsImpZero T ord h :=
  NSAbsLeTotal.existsImp7 h9 t ht hW hh

variable {T : (∀ v, arg77 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, arg77 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, arg77 v) × Fin R) → ℚ}

theorem integral_prodImp_powerOf (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((prodImpFin T m R).powerOf ν).fn39 u θ) := fun x => by
  rw [NSAbsLeTotal.prodImp_powerOf_eq_sumImp_eq_gt_fin]
  simpa using NSAbsLeTotal.sumImp_eq_pow_sum (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.powerOf ν w) x

theorem abs_prodImp_powerOf_abs {ord : V → ℕ} {h : ℝ} (hT : ExistsImpZero T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((prodImpFin T m R).powerOf ν).fn39 u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [NSAbsLeTotal.prodImp_powerOf_eq_sumImp]
  refine (NSAbsLeTotal.aux185 (hT.fn32 ν) (by positivity) _ hθ (fun _ => NSAbsLeTotal.eq_gt_of_sum) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem integral_and_abs_le (F : Flat) (y : V → Plane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, arg77 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (defSumLogStruct Y y) ≤ F.val (defSumLogStruct T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : Pred9 V m, Fin ν → arg77 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((prodImpFin T m R).powerOf ν).fn39 u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (defSumLogStruct a fun s => sumOneSmul y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (defSumLogStruct T y) + Flat.halfPerimeter y * Real.log 4 - κ * η) +
            (Flat.halfPerimeter fun s : Pred9 V m => sumOneSmul y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have h9 : T = Y + E := (add_sub_cancel Y T).symm
  have i1 : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, arg77 v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨NSAbsLeTotal.sumImpFin Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), NSAbsLeTotal.integral_sumImp _ hθ hY i1 _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (NSAbsLeTotal.abs_sumImp_abs_le _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [NSAbsLeTotal.prodImp_powerOf_eq_sumImp_eq_gt_fin, show powerOf ν T = powerOf ν (Y + E) from congrArg _ h9]
    refine NSAbsLeTotal.sumImp_eq_gt_fin _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.zero_le8 y) (Real.log_nonneg one_le_two)
    refine (NSAbsLeTotal.defSum_sumImp_eq_gt _ F y (β := F.val (defSumLogStruct T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (NSAbsLeTotal.defSum_sub_le_defSum F.toImpZeroImp y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [NSAbsLeTotal.eq_halfPerimeter2, NSAbsLeTotal.eq_halfPerimeter2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end CoreLib.Networks

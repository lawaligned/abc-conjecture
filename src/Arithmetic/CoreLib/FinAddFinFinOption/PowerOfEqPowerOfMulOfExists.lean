module

public import Arithmetic.CoreLib.FinAddFinFinOption.OneSuccOne
public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
import Arithmetic.CoreLib.FinAddFinFinOption.AbsEqLtSuccOfLeCardLeUnivTransEq

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace finAddFinFinOption
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem eqEq_eq_gt_of_eqEq_eq {ι : Type} [Fintype ι] [DecidableEq ι] (B : Struct63 g → ι → (NS3 → Q) → ℚ) :
    eqEq12 (fun s => ∑ i, B s i) = ∑ i : Struct63 g → ι, eqEq12 fun s => B s (i s) :=
  NSMemEqZero.eqEq_eq_gt_of_eqEq_eq B
theorem abs_eqEq_abs_le_prod_sum_abs (B : Struct63 g → (NS3 → Q) → ℚ) (x) : |(eqEq12 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  NSMemEqZero.abs_eqEq_abs_le_prod_sum_abs B x
theorem defSum_eqEq_comp_oneLast_le_sum_defSum {P : Type} (F : ImpZeroImp P) (B : Struct63 g → (NS3 → Q) → ℚ) (Φ : Pred58 g → P) :
    F.val (defSumLogStruct (eqEq12 B) (Φ ∘ oneLastZero)) ≤ ∑ s, F.val (defSumLogStruct (B s) (Φ ∘ oneSuccOne s)) :=
  NSMemEqZero.defSum_eqEq_comp_oneLast_le_sum_defSum F B Φ

variable (L : Fin 3 → (NS3 → Q) → ℚ)

theorem eq_sum_mem_powersetCard_univ_prod_mem (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    fn105 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * Pred41 L k τ M z :=
  NSMemEqZero.eq_sum_mem_powersetCard_univ_prod_mem L τ hμ z
theorem pred_eq_pred (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : NS3 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : Pred41 L k τ M z = Pred41 L k τ M z' :=
  NSMemEqZero.pred_eq_pred L τ M h

theorem aux294 {e b : ℝ} (h : Struct42 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (LabelledNetwork g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * powerOf j (fn107 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ aux25 g k j A A', (aux3 (X := fun _ _ => Fin k → Q) (fun i => fn246 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  NSMemEqZero.aux294 h g k j A A' θ

theorem powerOf_eq_powerOf_mul_of_exists [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : LabelledNetwork (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : LabelledNetwork a → Fin n → Q,
      powerOf n (fn107 a Q) x = powerOf j (fn107 (a * h) (Fin k → Q)) fun e => r e (x (oneDivNatDef e)) :=
  NSMemEqZero.powerOf_eq_powerOf_mul_of_exists hn

end finAddFinFinOption

end CoreLib

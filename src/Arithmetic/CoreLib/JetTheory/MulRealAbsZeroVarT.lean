module

public import Arithmetic.CoreLib.JetTheory.ZeroLtProdVar

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAbsZeroZero
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weightEq_one_eq_sum (p : ℕ) (a : Jet.Mon dep) : Jet.weightEqGt p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [Jet.weightEqGt, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem mem_abs_varT_dep_eq_gt_pow {p : ℕ} {N : ℝ} {a : Jet.Mon dep} :
    a ∈ abs4 (fun β : Jet.VarT dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ Jet.weightEqGt p 1 a < N := by
  rw [weightEq_one_eq_sum]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem absZero_zero_imp_eq {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : absZeroLeAndSum (0 : B → ℝ) c N = absZeroZeroSection B N := by
  ext x
  simp [absZeroZeroSection, absZeroLeAndSum, hc]

variable (S : Struct47 dep)

theorem one_le_pow_one2 (β : Jet.VarT dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem le_one15 : S.P.ε ≤ 1 := by
  have h := S.ok.one12
  have hb : (0 : ℝ) ≤ Fintype.card (Jet.VarT dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem card_varT_dep_mul_le_one_div : Fintype.card (Jet.VarT dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.one12, S.ok.ε_pos]

theorem mul_real_absZero_varT : S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) ≤ 2 * S.X.relAlgDef S.P := by
  have h := (abs_le.1 S.abs_relAlg_sub_mul).1
  have h₀ : 0 ≤ S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (card_varT_dep_mul_le_one_div S) h₀
  nlinarith

theorem zero_le_and_struct_prodVar_mul_real (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Struct47 dep,
    S.prodVarTDepPowOne * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) ≤
        (abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.prodVarTDepPowOne * ((1 + C * S.P.ε) * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N)) := by
  obtain ⟨C, hC, subLe⟩ := real_absZero_add_le (Jet.VarT dep)
  set b : ℝ := ((Fintype.card (Jet.VarT dep) : ℕ) : ℝ)
  have h6 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC h6, fun S => ⟨prod_mul_real_absZero (one_le_pow_one2 S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.zero_lt20
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.eqMul ▸ S.le235
  have h8 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h9 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h8.trans (card_varT_dep_mul_le_one_div S))
    linarith
  refine (abs_ncard_le_prod (one_le_pow_one2 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [absZero_zero_imp_eq (by positivity)]
  refine mul_le_mul_of_nonneg_left ((subLe _ _ hN h6 h9).1.trans ?_) S.zero_lt_prodVar.le
  rw [mul_assoc]
  gcongr

theorem zero_le_and_struct_exists_prodVar_mul (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Struct47 dep, ∃ V' : ℝ,
    S.prodVarTDepPowOne * V' ≤ (abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (Jet.VarT dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, subLe⟩ := real_absZero_add_le (Jet.VarT dep)
  set b : ℝ := ((Fintype.card (Jet.VarT dep) : ℕ) : ℝ)
  have h6 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.zero_lt20
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.eqMul]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [card_varT_dep_mul_le_one_div S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (absZeroZeroSection (Jet.VarT dep) (S.P.N - s)) ≤ volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) :=
    real_absZero_le_real_absZero le_rfl (by linarith)
  refine ⟨volume.real (absZeroZeroSection (Jet.VarT dep) (S.P.N - s)), prod_mul_real_absZero (one_le_pow_one2 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (subLe _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (absZeroZeroSection (Jet.VarT dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) := by gcongr
  linarith

end CoreLib.JetTheory.TransferProp.NSAbsZeroZero

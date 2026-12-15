import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.ModP.PredImpOfAbsOmega

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP CoreLib.ModP.NSImpImp2 MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

private theorem inv_pow_le_invPow {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ invPowDiv t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [invPowDiv, pow_succ, div_eq_mul_inv]
  gcongr

private theorem invPow_le_inv_pow {t : ℝ} (ht : 1 ≤ t) : invPowDiv t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem defGlobal2 : DefGlobalImpDefGlobalDefEq := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide x2 hj hz hzJ hε₁ hε₂ x3 x4 h₁ h₂
  have ok := wide.ok
  have x5 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, x6⟩ := Arithmetic2.NSDef.eq_add_abs (n := n) hA h₀ 4 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in Arithmetic2.NSDef.abs5, P s) → P s := fun h => Arithmetic2.NSDef.of_abs_iff.1 h s ok
  have x6 := ev x6
  have x7 := ev (Arithmetic2.NSDef.of_abs_mul n (C₀ := 10) (by omega))
  have hloc := ev (Arithmetic2.NSDef.dist_condProj_eq_gt_of_abs_primeWindow n h₀ 1 (Arithmetic2.NSDef.fn261 (by intro _ _; omega)))
  have fn218 := ev (Arithmetic2.NSDef.pred_of_abs_omega n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n (C₀ := 10) (by omega))
  obtain ⟨-, x8⟩ := ev Arithmetic2.NSDef.zero_le_one_add_div_sqrt_mul
  have hti := ev (Arithmetic2.NSDef.mul_lamInv_one_le_invPow 8 6 (Arithmetic2.NSDef.le204 (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and
  have hκ := ev (Arithmetic2.NSDef.mul_pow_le_lam 2 7 (Arithmetic2.NSDef.le204 (by norm_num)) (by omega))
  have x9 := ev (Arithmetic2.NSDef.mul_lam_pow_le 2 1 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)))
  obtain ⟨ht, h6, x10⟩ := ev Arithmetic2.NSDef.aux494
  have h8 := ev (Arithmetic2.NSDef.le254 16 (Arithmetic2.NSDef.le204 (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lam_pow_le (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  have tendstoAtTop : 16 ≤ s.J := h8.trans (h6.trans x10)
  obtain ⟨hQ, -, x11⟩ := one_le_expDiv_and (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.addOne2 j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => addOne_one_eq_add _ j
  have zero : ∀ p, (𝒮 p).T.addOne2 j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [TowerConstants2.addOne2, field6]
  set k := fn122 (fn284 s) + 2 with hk
  have x12 := pred_toInt (J := s.J) (z := z / 2 + s.logDefFilter n 10) (by linarith) (by linarith) 0
  have sY := pred_toInt (J := s.J) (z := z - Real.log (expDivTheorem z)) (by linarith) (by linarith) 1
  obtain ⟨x13, hg, x14⟩ := x7 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have h9 : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ fn284 s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ fn284 s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, fn122, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (fn144 k v) (by
    simpa [fn144] using (Nat.cast_le.2 v.2.le).trans h9)
  choose E' x14 using x14
  choose E₁ E₂ isUniform imp2 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.addOne2 j 1) ((𝒮 p).T.G j) _ _
    (expDivTheorem z) (E' p) (eqvIs_addOne _ hj m₁) (zero p ▸ eqvIs_addOne _ hj m₀) (addOne_ofRV _ hj m₁) (zero p ▸ addOne_ofRV _ hj m₀) x12.loc2 sY.loc2
    (fn218 z _ (by linarith) x13) (x14 p).1 (x14 p).2.1 (x14 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ x12
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : Arithmetic2.NSDef.ImpImp5 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, x12.loc2, sY.loc2, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    isUniform, fun p v => isUniform_addMul_permute_and (by linarith) (isUniform p) (imp2 p) (hg v)⟩
  obtain ⟨w, x15, x16⟩ := fibre (Q := expDivTheorem z) U hA wide x2 hj hQ (by linarith) hε₁ hε₂ x3 x4
  have t1 : 1 ≤ fn284 s := by linarith
  have x17 := inv_pow_le_invPow t1
  have x18 := invPow_le_inv_pow t1
  have h10 : (fn284 s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (fn284 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (fn284 s)⁻¹ ^ 5 ≤ (fn284 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h11 : 8 * s.lamInvPow 1 ≤ invPowDiv (fn284 s) := hti.trans x17
  have h14 : fn75 s * Real.log (expDivTheorem z) ≤ s.lam * s.J :=
    mul_le_mul x8 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have x19 := pos 1
  have hfin := x6 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * invPowDiv (fn284 s)) _ _ w _ hj m₁ (by linarith) x13 x15 ?_ x16 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine Arithmetic2.NSDef.predImp17 hfin le_rfl ?_
    have := pow_add_pow_le_pow_add (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using x9
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : invPowDefDef s 5 = (fn284 s)⁻¹ ^ 5 := rfl
    linarith

end Arithmetic2.E.Lifting

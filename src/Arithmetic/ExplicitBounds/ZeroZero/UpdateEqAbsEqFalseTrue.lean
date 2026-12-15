import Arithmetic.ExplicitBounds.ZeroZero.SqrtEqLevelGeZero
import Arithmetic.ExplicitBounds.ZeroZero.AndLevelAbsEqSmulIff
import Arithmetic.ExplicitBounds.ZeroZero.NonemptyRepStruct
import Arithmetic.ExplicitBounds.ZeroZero.PredMoveRepLevelPrimesOne
import Arithmetic.CoreLib.ModularVal.ZeroLeRel
import Arithmetic.CoreLib.ModP.PermutePairedEqPaired

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

private theorem updateEq_one_zero_eq {σ : Type} [DecidableEq σ] (Z : σ → omegaImpVariable) (α γ : σ) :
    updateEqGt Z α γ 1 0 = Z := by
  simp [updateEqGt]

private theorem pred_updateEq {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → omegaImpVariable} {p : ℝ}
    (eqGt5 : Pred48 Z Z' p) (α γ : σ) (b c : ℤ) : Pred48 (updateEqGt Z α γ b c) (updateEqGt Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert fintypeImp11 Z Z' p eqGt5 (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [updateEqGt, hx]

private theorem permuteDef_inv_permuteDef_eq {σ : Type} (g : RenamingGroup) (Z : σ → omegaImpVariable) : permuteDefUpdateEq g⁻¹ (permuteDefUpdateEq g
    Z) = Z :=
  funext fun α => ModP.NSOneAndImp.permute_inv_permute_eq g (Z α)

private theorem eq_of_exists_struct {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : Struct4 dep, G.Struct4.eq38 β₀ = l ∧ G.Struct4.eq40 β₀ = 0 ∧ ∀ β : Struct4 dep, G.Struct4.eq38 β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem updateEq_absEq_false_true {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : bool dep → omegaImpVariable)
    (z : ι → ℤ) (l : ι) (β₀ : Struct4 dep) (hl : G.Struct4.eq38 β₀ = l)
    (huniq : ∀ β : Struct4 dep, G.Struct4.eq38 β = l → β = β₀) :
    updateEqGt (G.absEqGt dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.absEqGt dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [updateEqGt, G.absEqGt]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [updateEqGt, G.absEqGt, hl]
    · have h6 : G.Struct4.eq38 β ≠ l := fun h => hβ (huniq β h)
      simp [updateEqGt, G.absEqGt, hβ, h6]

namespace PrimesFrameDep.RepStructDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimesFrameDep K dep τ}
  (V : a.RepStructDep)

theorem mul26 (h : K.LeZeroLevelDefDef) (hs : ZeroLtDep K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : Struct4 dep → ℝ≥0) (hz : a.Pred6 z) (hl : dep l = 1) (h8 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (h9 : g ≤ K.Q)
    (h10 : ∀ β, s β = if G.Struct4.eq38 β = l then 1 else 0) :
    NSFinsetPrimesImp.fn209 A u (g * K.sqrtDefEq) (V.moveRepStep ⟨z, s, 0, b⟩) (V.moveRepStep ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.fn171 2 * K.J := by
  have hN := h.leZero3
  obtain ⟨β₀, h11, h14, x2⟩ := eq_of_exists_struct hl
  have h15 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [h10, h11]
    · have h6 : G.Struct4.eq38 β ≠ l := fun h' => hβ (x2 β h')
      simp [h10, hβ, h6]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : Struct4 dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [h15]; split_ifs <;> simp, by simp⟩
  have hw : LeOneAnd s 0 := ⟨hst, β₀, Or.inl (by simp [h15])⟩
  obtain ⟨x3, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have h16 : field33 (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert field_eqLt_eq_add hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, eqLtOneZeroSection, h14, h15]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (sqrtEq_level_ge_zero hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.pow_le_pow2 (by norm_num)
    nlinarith [hN.le197]
  have h17 := fintypeImp32 a.frame a.boolDepImp 0 a.locAnd (a.move z)
  have z1 : K.ZeroLeCard (permuteDefUpdateEq (a.move z) a.frame) a.boolDepImp (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { locAnd := h17
      le24 := fun δ => (a.size δ).2
      card := (card_depBool_dep_le_pow_and_card hN hs).2.2
      ne := by simp
      field32 := a.field32 β₀
      field125 := x3.smul hN _ (V.rangeStepRep s 0)
      rep := hrep.smul hN _ a.locAnd.1
      fieldEqGtEqGt := h16
      sum_le := hsum }
  obtain ⟨f, x4, hcon⟩ := h.fintypeDecidable4 _ _ _ _ _ _ z1
  have h18 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.imp6 l = Real.exp (a.imp6 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.mulLeImp l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.zero_lt24.le (hN.one_le_pow2 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.imp6 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.imp6 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h8.le⟩
  have h19 : 0 < s₀ := by omega
  have h20 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have h22 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have h24 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h19 h20
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos h20 h19)]
    linarith
  have h25 : 0 < K.k := by have := hN.nodes.1; omega
  have h26 : (0 : ℝ) < K.k := by exact_mod_cast h25
  obtain ⟨hC₁, hC₂, x5, -⟩ := hN.le_and_le_mul
  have hφ : 0 ≤ g * K.sqrtDefEq := mul_nonneg hg hN.zero_lt_sqrtDef.le
  have h27 : 1 ≤ K.fn171 4 := hN.one_le25 (by norm_num)
  have h28 : (K.k : ℝ) * (2 * K.fn171 60) ≤ K.k * K.fn171 52 := by
    have := hN.mul_le17 (i := 52) (j := 60) (by norm_num)
    have := hN.zero_lt27 60
    gcongr
    linarith
  have h29 : (K.k : ℝ) * (2 * K.fn171 60) ≤ K.k * K.fn171 50 :=
    h28.trans (by gcongr; exact hN.le256 (by norm_num))
  have h30 : 2 ≤ K.Q ^ 10 := by
    have := hN.mul_pow_le_pow3 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have h33 : 100 ≤ K.Q ^ 9 := by
    have := hN.mul_pow_le_pow3 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, h34⟩ := hcon s₀ u ⌈g * K.sqrtDefEq⌉₊ (K.k * ⌈K.fn171 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.fn171 4⌉₊ : ℕ)) h19 h20 (Nat.mul_pos h25 x5)
  have h35 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.fn171 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.fn171 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have h36 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have h37 : (V.level s 0 b : ℝ) - ⌈K.fn171 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ h26]
    linarith
  have h38 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ h26]
    linarith
  have hw₁ := V.mulSqrtDefLe s 0 b
  have hw₂ := V.mulSqrtDefLe s 0 (b - g)
  have hG₁ : g * K.sqrtDefEq ≤ ⌈g * K.sqrtDefEq⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.sqrtDefEq⌉₊ : ℝ) < g * K.sqrtDefEq + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.fn171 4 := by
    rw [abs_le]
    constructor <;> linarith
  have h39 : ((c - ⌈g * K.sqrtDefEq⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.sqrtDefEq⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.sqrtDefEq⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.fn171 4 := by
    rw [h39, sub_div, mul_div_cancel_right₀ _ h26.ne', abs_le]
    constructor <;> linarith
  have hf₀ := x4 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, updateEq_one_zero_eq] at hf₀
  have h40 : K.AndLevelMul (G.absEqGt dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.fn171 52) 90 2 :=
    (hf₀.andLevel2 (i := 97) hN (a.field144 z hz)).mono hN h28 (by norm_num) le_rfl
  have h41 := hf₀.smul hN (a.move z)⁻¹ h17.1
  rw [permuteDef_inv_permuteDef_eq] at h41
  have hHL := a.mul_sumTotal_boolDep_dep hN hs K.k s 0 _ h25 hst (h41.mono hN h29 (by norm_num) h30)
  rw [LevelDefImp.smul_eq10 _ hf₀.1.1] at hHL
  rw [LevelDefImp.smul_eq10 _ (V.rangeStepRep s 0)] at h34
  have h42 := (x4 s₀ h22).andLevel2 (i := 97) hN (pred_updateEq (a.field144 z hz) _ _ 1 _)
  rw [hs₀, updateEq_absEq_false_true a.frame z l β₀ h11 x2] at h42
  have h43 : ∀ β, s β ≤ (0 : Struct4 dep → ℝ≥0) β ∨ Function.update z l 0 (G.Struct4.eq38 β) = 0 := by
    intro β
    by_cases hβ : G.Struct4.eq38 β = l
    · right
      simp [hβ]
    · left
      simp [h10, hβ]
  have h44 : K.AndLevelMul (G.absEqGt dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.fn171 52) 90 2 := by
    rw [LevelDefImp.andLevel_absEq_smul_iff a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [LevelDefImp.andLevel_absEq_smul_iff a.frame (Function.update z l 0) s 0 _ _ _ _ _ h43] at h42
    exact h42.mono hN h28 (by norm_num) le_rfl
  have ts₁ := a.pred_step_absFalse_one hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.fn171 4) h25 hw
    h40 hd₁
  have ts₂ := a.pred_step_absFalse_one hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.sqrtDefEq⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.fn171 4) h25 hw h44 hd₂
  rw [h39] at ts₂
  have p3 : a.Pred6 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have x6 := (pred_moveRep_levelPrimes_one hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have x7 := (pred_moveRep_levelPrimes_one hN hs V ⟨0, s, 0, b - g⟩ ⟨p3, hw⟩).1
  have dA := x6.spread_le_mul_add hN hs ts₁ (by omega)
  have h45 := ts₂.spread_le_mul_add hN hs x7 (by omega)
  have hmid : NSFinsetPrimesImp.fn209 A u ⌈g * K.sqrtDefEq⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ * K.k)) ≤ 5 * K.fn171 5 * K.J := by
    have hX := (NSFinsetPrimesImp.globalSystem49 A u (⌈g * K.sqrtDefEq⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have h46 : (1 : ℝ) ≤ K.k * K.fn171 9 * K.lamDefEq :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast h25)
        (hN.one_le25 (by norm_num))) hN.one_le_lamDef
    have tendstoAtTop := le_mul_of_one_le_left hN.zero_lt24.le h46
    have h47 : (K.k : ℝ) * (K.fn171 60 * K.lamDefEq * K.J) ≤
        K.k * (K.fn171 9 * K.lamDefEq * K.J) := by
      have := hN.le256 (i := 9) (j := 60) (by norm_num)
      have := hN.zero_lt_lamDef
      have := hN.zero_lt24
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h26.le) hX
    have hB := mul_le_mul_of_nonneg_left hD h26.le
    have e : (K.k : ℝ) * K.fn171 4 * (5 * K.fn171 5 * K.J) =
        5 * (K.k * K.fn171 9 * K.lamDefEq * K.J) := by
      linear_combination (5 * K.k * K.J) * K.mul_eq_add_mul_lamDef 4 5
    push_cast at h34
    refine le_of_mul_le_mul_left ?_ (mul_pos h26 (hN.zero_lt27 4))
    linarith
  have hmono := (NSGlobalSystemDegree.globalSystem66 A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.sqrtDefEq ≤ K.lamDefEq := by
    linarith [hN.div_mul_lamDef_le.2, hN.zero_lt_lamDef]
  have h48 : g * K.sqrtDefEq ≤ K.Q * K.lamDefEq :=
    mul_le_mul h9 hσ hN.zero_lt_sqrtDef.le hN.zero_lt26.le
  have x8 := hN.mul_div_pow_le zero_le_one (i := 4) (j := 32) (by norm_num)
  have x9 := hN.mul_div_pow_le zero_le_one (i := 4) (j := 60) (by norm_num)
  have x10 := hN.zero_lt_lamDef.ne'
  have hq4 := (hN.zero_lt_pow3 4).ne'
  have hr₁ : 2 * (2 * K.fn171 4) / K.lamDefEq = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [LevelDefImp.eq_lamDef_div_pow]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.fn171 4) / K.lamDefEq = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [LevelDefImp.eq_lamDef_div_pow]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at h45
  have x11 := ModularVal.zero_le_rel ((f 0).step c) (V.moveRepStep ⟨z, s, 0, b⟩)
  have x12 := ModularVal.zero_le_rel (V.moveRepStep ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ * K.k))
  rw [ModularVal.spread_eq_rel_add] at dA h45
  have hrel : ModularVal.rel (V.moveRepStep ⟨z, s, 0, b⟩) ((f 0).step c) +
      ModularVal.rel ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ * K.k))
        (V.moveRepStep ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.zero_lt_pow3 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have h49 : Real.log u * (g * K.sqrtDefEq) * (ModularVal.rel (V.moveRepStep ⟨z, s, 0, b⟩)
      ((f 0).step c) + ModularVal.rel ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ * K.k))
        (V.moveRepStep ⟨0, s, 0, b - g⟩)) ≤ 90 * K.fn171 3 * K.J := by
    have tendstoAtTop := hN.zero_lt24
    have h₁ : Real.log u * (g * K.sqrtDefEq) ≤ 3 * K.J * (K.Q * K.lamDefEq) :=
      mul_le_mul h24 h48 hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (ModularVal.zero_le_rel _ _) (ModularVal.zero_le_rel _ _))
      (by have := hN.zero_lt26; have := hN.zero_lt_lamDef; positivity)
    have e : 3 * K.J * (K.Q * K.lamDefEq) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.fn171 3 * K.J := by
      have := hN.zero_lt26.ne'
      rw [LevelDefImp.eq_lamDef_div_pow]
      field_simp
      ring
    linarith
  have hfin : 90 * K.fn171 3 * K.J + 5 * K.fn171 5 * K.J ≤ 3 * K.fn171 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.mul_le17 (i := 2) (j := 3) (by norm_num)) hN.zero_lt24.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.mul_le17 (i := 2) (j := 5) (by norm_num)) hN.zero_lt24.le
    have h₃ := mul_pos (hN.zero_lt27 2) hN.zero_lt24
    linarith
  have t₁ := NSFinsetPrimesImp.globalSystem95 A u _ (V.moveRepStep ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.moveRepStep ⟨0, s, 0, b - g⟩) hφ
  have t₂ := NSFinsetPrimesImp.globalSystem95 A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ * K.k)) (V.moveRepStep ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (NSFinsetPrimesImp.globalSystem49 A u _ (V.moveRepStep ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (NSFinsetPrimesImp.globalSystem49 A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.sqrtDefEq⌉₊ *
      K.k))
    (V.moveRepStep ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end PrimesFrameDep.RepStructDep

end ExplicitBounds2.ZeroZero2

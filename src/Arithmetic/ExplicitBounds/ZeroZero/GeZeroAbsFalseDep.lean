import Arithmetic.ExplicitBounds.ZeroZero.SqrtEqLevelGeZero

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open Function

section Extend

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem sum_extend_zero_ge {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem sumMul_eq_gt_extend [DecidableEq σ'] (S : FinsetPrimesMem d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    NSEqGtExists.sumMulEqMin S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, eqMin σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [NSEqGtExists.sumMulEqMin, mul_assoc, ← Finset.mul_sum]
  exact sum_extend_zero_ge (hf.prodMap injective_id) w _

private theorem sqrtEq_extend_map_zero [DecidableEq σ] [DecidableEq σ'] (S : FinsetPrimesMem d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    NSEqGtExists.sqrtEqGt S (extend (Prod.map f id) w 0) 0 = NSEqGtExists.sqrtEqGt S w 0 := by
  simp only [NSEqGtExists.sqrtEqGt, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [sumMul_eq_gt_extend S hf, NSEqGtExists.sumMulEqMin]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (eqMin σ' n S.κ _ _), sum_extend_zero_ge (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [eqMin, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem sumTotal_eq_sum_mul {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.sumTotalOfEq z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [LevelDefImp.sumTotalOfEq, NSAbsFinEq.totalOf, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem mul_le_lamDef_pow (h : K.LeZeroLt) {m z : ℝ} (hm : m ≤ K.Q)
    (h6 : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.lamDefEq ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have x2 := K.level.zeroLe5
  have hκ : K.level.κ ≤ 2 / 5 * K.lamDefEq ^ 2 := h.powDivLeAnd.2.1.trans h.powDivLeAnd.2.2
  have hQ := h.zero_lt26
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.lamDefEq ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.lamDefEq ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.pow_mul_div_pow K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem dep_mul_add_one (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {ℓ : ℝ}
    (hℓ : K.divPowDef - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : Struct4 dep → ℝ≥0) (p : bool dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * absInlEq20 K dep (absFalseEqGtDep K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, eqMin (DepBoolDep K dep) n K.level.κ
          (Prod.map (absFalseEqGtDep K dep τ) id p) y * (absInlEqGtDep K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.lamDefEq ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, eqMin (DepBoolDep K dep) n K.level.κ
    (Prod.map (absFalseEqGtDep K dep τ) id ((β, b), j)) y * (absInlEqGtDep K dep τ y : ℝ)
  have hκ := K.level.zeroLe5
  have tendstoAtTop := h.zero_lt24.le
  have h6 : ∀ x y, 0 ≤ eqMin (DepBoolDep K dep) n K.level.κ x y := fun x y => by
    unfold eqMin; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (h6 _ _) (absInlEqGtDep K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.divPowDef :=
    div_le_div_of_nonneg_left tendstoAtTop (h.zero_lt_pow3 13) (h.pow_le_pow2 (by norm_num))
  have h8 : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.Struct4.eq40 β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * absInlEq20 K dep (absFalseEqGtDep K dep τ (β, b)) ≤
      ℓ * S + K.lamDefEq ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.le191
  obtain ⟨x2, hP0, x3, x4, hW⟩ := h.field165
  cases b with
  | true =>
    have hc := mul_le_lamDef_pow h hm x2 (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg h8 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := one_le_mulPow_and hs (G.Struct4.eq38 β)
    have hr' : (mulPowAdd K τ (G.Struct4.eq38 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (mulPowAdd K τ (G.Struct4.eq38 β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have arg18 : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (h6 _ y)
        (absInlEqGtDep K dep τ y).2) (Finset.mem_univ (absFalseEqGtDep K dep τ (β, false), j)))
      simp [absInl_dep_absFalse_dep hs, eqMin, eqLtOneZeroSection, hj, r]
    have hz : K.field50 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have h9 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.one_le_pow2 13]
      have h10 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.pow_mul_div_pow K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h9 (div_nonneg tendstoAtTop (h.zero_lt_pow3 60).le)
      linarith [h.mul_div_pow_le tendstoAtTop (i := 12) (j := 47) (by norm_num)]
    have h11 : 0 ≤ K.field50 := by linarith [div_nonneg tendstoAtTop (h.zero_lt_pow3 12).le]
    have hc := mul_le_lamDef_pow h hm (by positivity) hz
    have x5 := mul_le_mul hℓ arg18 (by positivity) h8
    rw [show absInlEq20 K dep (absFalseEqGtDep K dep τ (β, false)) = K.field50 + r * K.divPowDef from
      absInl_dep_eq_field β hr]
    nlinarith

theorem ge_zero_absFalse_dep (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (N : ℕ)
    (s t : Struct4 dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.divPowDef - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : DepBoolDep K dep × Fin n → ℝ≥0,
      (∀ α j, a (absFalseEqGtDep K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (absFalseEqGtDep K dep τ) → a x = 0) ∧
      NSEqGtExists.sqrtEqGt K.level a 0 ≤ N * (K.Q * K.lamDefEq) ∧
      N * (K.sumTotalOfEq (absInlEq20 K dep ∘ absFalseEqGtDep K dep τ) (G.wt dep s t) -
          2 * K.fn171 10 * K.lamDefEq * K.J) ≤
        ℓ * NSEqGtExists.sumMulEqMin K.level
            (fun x => (a x : ℝ)) fun x => (absInlEqGtDep K dep τ x : ℝ) := by
  have hf := injective_absFalse_dep hs
  obtain ⟨hgd, hsum⟩ := sqrtEq_level_ge_zero h hs N s t hst
  refine ⟨extend (Prod.map (absFalseEqGtDep K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : DepBoolDep K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [sqrtEq_extend_map_zero K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.zero_lt26 h.zero_lt_lamDef]
  · rw [sumMul_eq_gt_extend K.level hf, sumTotal_eq_sum_mul]
    have hc : K.lamDefEq ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.fn171 10 * K.lamDefEq * K.J := by
      have := h.zero_lt26.ne'
      rw [K.eq_lamDef_div_pow]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => dep_mul_add_one h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have x2 := mul_le_mul_of_nonneg_left hsum (by have := h.zero_lt24; positivity :
      0 ≤ K.lamDefEq ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left x2 N.cast_nonneg]

end ExplicitBounds2.ZeroZero2

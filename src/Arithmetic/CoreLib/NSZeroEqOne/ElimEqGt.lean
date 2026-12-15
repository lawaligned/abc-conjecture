module

public import Arithmetic.CoreLib.NSZeroEqOne.DimOfEqOneMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSZeroEqOne
open LatticeSystem LatticeSystem.Sub

theorem integral_le_mul_sub {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (h6 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => h6 a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : FinSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def eqGtSub2 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  fn46 (castMat K v) fun i => (y i).step (a - β i)

theorem dimOf_eq_sub_lt (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    dimOfEqGt v y β a = FinSystem.dimOf (eqGtSub2 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [dimOfEqGt, iSup_eq_castMat, eqGtSub2]

theorem antitone_eqGt2 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (eqGtSub2 v y β) :=
  fun _ _ h => le230 _ fun i => (y i).anti (sub_le_sub_right h _)

theorem step_sub_along_eq (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).along (fun j => (v j i : K)) ≤ eqGtSub2 v y β a :=
  along_eq_gt_le (castMat K v) (fun i => (y i).step (a - β i)) i

theorem sub9 [DecidableEq ρ] (hm : M.totalOf = 1) {v : Matrix ρ κ ℤ} (fn94 : ExistsEqOne v) {y : κ → M.F}
    {β sh : κ → ℝ} (h8 : ∀ β', fn254 v y β + ∑ i, sh i * (β' i - β i) ≤ fn254 v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (h6 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).along (fun j => (v j k : K)) ≤ eqGtSub2 v y β a)
    (h₂ : ∀ a, c < a → FinSystem.dimOf (M := M) (eqGtSub2 v y β a ⊔ ((y k).step (a - δ - β k)).along fun j => (v j k : K)) -
      FinSystem.dimOf (eqGtSub2 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, eqGtSub2 v y β' a ≤ eqGtSub2 v y β a ⊔ ((y k).step (a - δ - β k)).along fun j => (v j k : K) :=
    fun a => le150 fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (step_sub_along_eq v y β a i).trans le_sup_left
  have hint := integrable_dimOf2 hm fn94 y
  have key := integral_le_mul_sub ((hint β').sub (hint β)) hg h6 hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := h8 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, fn254, fn254] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := FinSystem.dimOf_le_dimOf2 ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, dimOf_eq_sub_lt]
    linarith
  · have := FinSystem.dimOf_le_dimOf2 (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, dimOf_eq_sub_lt]
    linarith

structure ZeroEqOne [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = fn46 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ along (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def elimEqGtSmulEq (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def elimEqGt4 (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem existsEq_fromCols_one_matrix [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    ExistsEqOne (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem eq_gt_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace ZeroEqOne
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : ZeroEqOne y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (h9 : 0 < ϑ)
include h

theorem add_one_le_pow_add_one2 (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.add_one_le_pow_add_one2 ⟨k, hk⟩)

theorem along_eq_gt_top (i : Fin n) : along (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_eq_gt (hm : M.totalOf = 1) :
    ∑ k, Sum.elim (fun j => FinSystem.dimOf ((y j).step (b j)))
      (fun i : Fin n => FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i)),
    Finset.sum_range_sub (fun i => FinSystem.dimOf (S i)), h.zero, h.last, dimOf_eq_one_matrix, FinSystem.dimOf_top_sub_eq, hm]
  ring

include hξ h9

theorem le_eqGt_fromCols_one {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ eqGtSub2 (Matrix.fromCols 1 v) (elimEqGtSmulEq n y ξ) (elimEqGt4 n b ξ ϑ) a := by
  have h10 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine le150 fun j => le_trans ?_ (step_sub_along_eq _ _ _ a (.inl j))
    rw [eq_gt_fromCols_one]
    refine along_along _ ?_
    simp only [elimEqGtSmulEq, elimEqGt4, Sum.elim_inl, RFiltration.smul_step_step hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ h10]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (step_sub_along_eq _ _ _ a (.inr ⟨k, hk⟩)))
    refine along_along _ ?_
    simp only [elimEqGtSmulEq, elimEqGt4, Sum.elim_inr, RFiltration.zero_rFiltration_step_zero]
    rw [ite_eq_left (by linarith)]

variable (hm : M.totalOf = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h8 : ∀ β', fn254 (Matrix.fromCols 1 v) (elimEqGtSmulEq n y ξ) (elimEqGt4 n b ξ ϑ) + ∑ i, sh i * (β' i - elimEqGt4 n b ξ ϑ i) ≤
    fn254 (Matrix.fromCols 1 v) (elimEqGtSmulEq n y ξ) β')
include hm h8

theorem inr_le_dimOf_add (i : Fin n) : sh (.inr i) ≤ FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i) := by
  have hC : 0 ≤ FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i) := sub_nonneg.2 (FinSystem.dimOf_le_dimOf2 (h.add_one_le_pow_add_one2 i))
  set C := FinSystem.dimOf (S (i + 1)) - FinSystem.dimOf (S i) with h14
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' h11 => by
    by_cases h' : a' ≤ c
    · simp [h', h11.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := sub9 hm (existsEq_fromCols_one_matrix v) h8 (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) h9 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (along_along _ le_top).trans ((h.along_eq_gt_top i).trans (h.le_eqGt_fromCols_one hξ h9 i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [elimEqGtSmulEq, Sum.elim_inr, RFiltration.zero_rFiltration_step_zero, show elimEqGt4 n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (dimOf_sub_dimOf_le (h.le_eqGt_fromCols_one hξ h9 i.2.le (by linarith)) _).trans ?_
      rw [h14, h.succ i]
      exact le_rfl
    · rw [along, LatticeSystem.Sub.bot_sub_map_eq, sup_bot_eq, sub_self]

theorem inl_le_dimOf_step (j : ρ) : sh (.inl j) ≤ FinSystem.dimOf ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have h10 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (elimEqGtSmulEq n y ξ (.inl j)).step (a - elimEqGt4 n b ξ ϑ (.inl j)) :=
    fun _ _ h11 => (elimEqGtSmulEq n y ξ (.inl j)).anti (sub_le_sub_right h11 _)
  have key := sub9 hm (existsEq_fromCols_one_matrix v) h8 (.inl j)
    (g := fun a => FinSystem.dimOf ((elimEqGtSmulEq n y ξ (.inl j)).step (a - elimEqGt4 n b ξ ϑ (.inl j))))
    (fun _ _ h11 => FinSystem.dimOf_le_dimOf2 (hanti h11)) (fun _ => FinSystem.zero_le_dimOf _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.le_eqGt_fromCols_one hξ h9 le_rfl ha))
    fun a _ => dimOf_along_sub_dimOf _ (hanti (sub_le_self a zero_le_one)) (step_sub_along_eq _ _ _ a _)
  simp only [elimEqGtSmulEq, elimEqGt4, Sum.elim_inl, RFiltration.smul_step_step hξ] at key
  convert key using 3
  field_simp
  ring
end ZeroEqOne

theorem tendsto_eq_gt_dimOf (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => FinSystem.dimOf (y.step (b - c / Real.exp t))) atTop (𝓝 (FinSystem.dimOf (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ ValLattice.tendsto_eq_gt_atTop_iInf hanti

end NSZeroEqOne
end CoreLib

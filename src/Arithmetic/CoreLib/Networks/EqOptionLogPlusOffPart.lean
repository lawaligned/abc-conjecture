module

public import Arithmetic.CoreLib.Networks.ZeroAbbrevFin

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEqImpEq
open Flat (halfPerimeter)

theorem zero_lt_logRatio (j : ℕ) : 0 < logRatio j := Real.sqrt_pos.2 (by positivity)

theorem logRatio_pow_eq_div_pow (j : ℕ) : logRatio j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_logRatio_zero : Tendsto logRatio atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def offPart (j : ℕ) : ℝ := √(logRatio j)

theorem zero_lt_offPart (j : ℕ) : 0 < offPart j := Real.sqrt_pos.2 (zero_lt_logRatio j)

theorem tendsto_offPart_atTop_zero : Tendsto offPart atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_logRatio_zero.sqrt

theorem sub_offPart_le_mul (x : ℝ) : ∀ᶠ j in atTop, -offPart j ≤ x * logRatio j := by
  have h : Tendsto (fun j => x * offPart j) atTop (𝓝 0) := by simpa using tendsto_offPart_atTop_zero.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : offPart j * offPart j = logRatio j := Real.mul_self_sqrt (zero_lt_logRatio j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (offPart j)]
  exact mul_le_mul_of_nonneg_right hj (zero_lt_offPart j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def divSqrtMul (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * logRatio j

def mulSum (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := logRatio j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def eqOptionLogPlusOffPart (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : LabelledNetwork (Fin4 (n j)) :=
  eqOptionFinEqRec (n j) (logPlus (offPart j)) (zeroAbbrevFin (divSqrtMul e j ξ)) (-mulSum n e j ξ - offPart j / 2 * Real.log (Fintype.card (Fin4 (n j))))

theorem eqOption_eq_eqOption_logPlus (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (eqOptionLogPlusOffPart n e ξ j).up h =
    eqOptionFinEqRec (n j) (logPlus (offPart j)) (zeroAbbrevFin (divSqrtMul e j ξ))
      (-mulSum n e j ξ + h - offPart j / 2 * Real.log (Fintype.card (Fin4 (n j)))) :=
  congrArg (eqOptionFinEqRec (n j) (logPlus (offPart j)) (zeroAbbrevFin (divSqrtMul e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem tendstoEq_atTop_eqOption : TendstoEqGt atTop (eqOptionLogPlusOffPart n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : Plane)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => offPart j + (∑ r, |ξ r / √(e r)|) * logRatio j) atTop (𝓝 0) := by
    simpa using tendsto_offPart_atTop_zero.add (tendsto_logRatio_zero.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => LabelledNetwork.zero_le_field2 _) (fun j => ?_) hlim
  have : Nonempty (eqOptionLogPlusOffPart n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * logRatio j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (zero_lt_logRatio j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (zero_lt_offPart j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (zero_lt_logRatio j).le
    rw [divSqrtMul, abs_mul, abs_of_pos (zero_lt_logRatio j)]
    linarith [zero_lt_offPart j]

theorem zeroAbbrev_divSqrt_one_sub (j : ℕ) (ξ field47 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    zeroAbbrevFin (divSqrtMul e j ((1 - θ) • ξ + θ • field47)) = (1 - θ) • zeroAbbrevFin (divSqrtMul e j ξ) + θ • zeroAbbrevFin (divSqrtMul e j field47) := by
  funext r
  ext i
  fin_cases i
  · simp [zeroAbbrevFin, divSqrtMul]
    ring
  · simp [zeroAbbrevFin]

theorem mulSum_one_sub_smul (j : ℕ) (ξ field47 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    mulSum n e j ((1 - θ) • ξ + θ • field47) = (1 - θ) * mulSum n e j ξ + θ * mulSum n e j field47 := by
  simp only [mulSum, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem eqOption_one_sub_smul (j : ℕ) (ξ field47 : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (eqOptionLogPlusOffPart n e ((1 - θ) • ξ + θ • field47) j).up ((1 - θ) * h + θ * h') =
      eqOptionFinEqRec (n j) (logPlus (offPart j)) ((1 - θ) • zeroAbbrevFin (divSqrtMul e j ξ) + θ • zeroAbbrevFin (divSqrtMul e j field47))
        ((1 - θ) * ((eqOptionLogPlusOffPart n e ξ j).up h).field7 + θ * ((eqOptionLogPlusOffPart n e field47 j).up h').field7) := by
  rw [eqOption_eq_eqOption_logPlus, eqOption_eq_eqOption_logPlus, eqOption_eq_eqOption_logPlus, zeroAbbrev_divSqrt_one_sub, mulSum_one_sub_smul]
  congr 1
  simp only [eqOptionFinEqRec]
  ring

def EqOneSub (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem eqOne6 (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : EqOneSub θ a a a :=
  Tag.ext (by module) (by ring)

theorem le_pow_one_sub {𝒰 : Filter ℕ} [𝒰.NeBot] {r : FintypeImpTagNamespace _ _} (hr : FintypeImpTag5 F 𝒰 1 (eqOptionLogPlusOffPart n e) (eqOptionLogPlusOffPart n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' h6 : κ → Tag _} {a a' h8 : ι → Tag _} (hb : ∀ k, EqOneSub θ (b k) (b' k) (h6 k))
    (ha : ∀ i, EqOneSub θ (a i) (a' i) (h8 i)) :
    (r.N h6 h8 m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr h6 h8 m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have h9 := funext fun k => (congrArg₂ (fun ζ h => (eqOptionLogPlusOffPart n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (h6 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (eqOption_one_sub_smul n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (eqOptionLogPlusOffPart n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (h8 i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (eqOption_one_sub_smul n e j _ _ _ _ θ)
  rw [h9, hcol]
  exact eqGt_eq_gt_eqOption F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem zero_lt2 : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_eq_gt_one2 (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * logRatio j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have h6 : Tendsto (fun j => √(1 ^ 2 + (d * logRatio j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_logRatio_zero.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div h6 two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * logRatio j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * logRatio j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * logRatio j) ^ 2) = s at hsq
  rw [mul_pow, logRatio_pow_eq_div_pow] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_eq_gt_paired (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (paired 1 (eqOptionLogPlusOffPart n e ζ j) (eqOptionLogPlusOffPart n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_eq_gt_one2 hn r (ξ r / √(e r) - ζ r / √(e r))
  have x2 : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [x2] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [zero_lt2 he hn, eventually_all.2 fun r => sub_offPart_le_mul (ξ r / √(e r)),
    eventually_all.2 fun r => sub_offPart_le_mul (ζ r / √(e r))] with j hpos hξ hζ
  have h6 : ∀ x : ℝ, (!₂[x, 0] : Plane) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have h8 : ∀ r, halfPerimeter ![logPlus (offPart j), zeroAbbrevFin (divSqrtMul e j ξ) r, logPlus (offPart j) + !₂[0, 1], zeroAbbrevFin (divSqrtMul e j ζ) r + !₂[0, 1]] =
      (divSqrtMul e j ξ r + divSqrtMul e j ζ r + 2 * offPart j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * logRatio j) ^ 2)) / 2 := fun r => by
    rw [logPlus, zeroAbbrevFin, zeroAbbrevFin, h6, h6, divSqrtMul, divSqrtMul, halfPerimeter_zero_eq_sub (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [eqOptionLogPlusOffPart, eqOptionLogPlusOffPart, paired_eqOption_eq_exp F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_fin_eq hpos]
  simp only [h8, mulSum, divSqrtMul, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_eq_gt_eqGt_one_eq_gt {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : FintypeImpTagNamespace _ _} (hr : FintypeImpTag5 F 𝒰 1 (eqOptionLogPlusOffPart n e) (eqOptionLogPlusOffPart n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (eqGt20 1 (fun k => (eqOptionFin (n j) j (b k).c).up (-(b k).h))
      (fun i => (eqOptionFin (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have eqOptionFin : ∀ (ξ : Fin q → ℝ) j h, (eqOptionLogPlusOffPart n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      eqOptionFinEqRec (n j) (logPlus (offPart j)) (zeroAbbrevFin fun i => ξ i * logRatio j) (-(logRatio j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        offPart j / 2 * Real.log (Fintype.card (Fin4 (n j)))) := fun ξ j h => by
    have h6 : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [eqOption_eq_eqOption_logPlus]
    unfold divSqrtMul mulSum
    simp only [h6]
  simp only [one_mul, Function.comp_apply, Tag.map, eqOptionFin] at hL
  have h8 : Tendsto (fun j => Real.exp (-(offPart j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendsto_offPart_atTop_zero.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((zero_lt2 he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (Fin4 (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    aux231 F (n := n j) m (fun k i => (b k).c i * logRatio j)
      (fun k => -(logRatio j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * logRatio j)
      (fun k => -(logRatio j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (zero_lt_offPart j)
      (fun k i => mul_nonneg (hb k i) (zero_lt_logRatio j).le) fun k i => mul_nonneg (ha k i) (zero_lt_logRatio j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul h8) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end CoreLib.Networks.NSEqImpEq

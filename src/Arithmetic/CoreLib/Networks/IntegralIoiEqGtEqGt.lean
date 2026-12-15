module

public import Arithmetic.CoreLib.Networks.LogAbsEqGtInlTrue

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace CoreLib.Networks.NSTypeEqGt
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ} {j n : ℕ}
  {s : ImpImp4 BitIdx ρ κ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}

theorem zero_le_logImage (Y : VarT BitIdx) (I : Finset BitIdx) (j : ℕ) : 0 ≤ logImageCMFieldProperties Y I j := Real.log_natCast_nonneg _

theorem logImage_le_logImage {Y Y' : VarT BitIdx} (h : Y ≤ Y') : logImageCMFieldProperties Y' I j ≤ logImageCMFieldProperties Y I j := by
  classical
  have hf : Function.FactorsThrough (CMFieldProperties.fn225 Y' : CMFieldProperties I j → _) (CMFieldProperties.fn225 Y) := fun _ _ => CMFieldProperties.eq555 h
  refine log_le_log3 (card_le_card_of_surjOn (Function.extend (CMFieldProperties.fn225 Y) (CMFieldProperties.fn225 Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrableOn_eq_gt_logImage {x : VarPath BitIdx} (hx : x.Tame I) (j : ℕ) :
    IntegrableOn (fun t => logImageCMFieldProperties (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logImageCMFieldProperties (x t) I j := fun _ _ h => logImage_le_logImage (hx.mono h)
  have h1 : IntegrableOn (fun t => logImageCMFieldProperties (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), logImage_top_eq_zero]

theorem logRatio_eq_logRatio_mul_mul (x : VarPath BitIdx) (I : Finset BitIdx) (j : ℕ) :
    logRatioDivMul x I j = (∫ t in Set.Ioi (0 : ℝ), logImageCMFieldProperties (x (t * (logRatio j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => logImageCMFieldProperties (x t) I j) 0 (inv_pos.2 (zero_lt_logRatio j)), logRatioDivMul, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem integralIoi_eqGt_eq_gt (hx : ∀ c, (s.x c).Tame I) {M : ℝ} (h6 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : eqGtEq7 s I E j n τ ≠ 0) : integralIoiZero (eqGtEq7 s I E j n τ) (fun e : E => e * logRatio j) ≤
      ∑ c, inlFalseInl τ c * logRatioDivMul (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := zero_lt_logRatio j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * logRatio j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => inlFalseInl τ c * logImageCMFieldProperties (s.x c (t * (logRatio j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have x2 (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => logImageCMFieldProperties (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrableOn_eq_gt_logImage (hx c) j)
    exact this.const_mul _
  have h8 (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_logImage ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * logRatio j then logAbsExists (eqGtEq7 s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => x2 c)) ?_
    · split_ifs
      exacts [zero_le_logAbs .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (h8 t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * logRatio j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (logAbs_eqGt_inr_le hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (logImage_le_logImage ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (h8 t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * logRatio j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg h6 hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, inlFalseInl τ c * logRatioDivMul (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, logRatio_eq_logRatio_mul_mul]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => x2 c), integral_finsetSum _ fun c _ => x2 c,
    hA, hB] at hle
  rw [integralIoiZero]
  nlinarith [mul_le_mul_of_nonneg_left (logRatio_le j) (mul_nonneg h6 hκ)]

end CoreLib.Networks.NSTypeEqGt

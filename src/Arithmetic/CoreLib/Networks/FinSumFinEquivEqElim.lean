module

public import Arithmetic.CoreLib.Networks.FinAddOneImpVarT
public import Arithmetic.CoreLib.Networks.OneEqEqOptionEqGt
public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace CoreLib.Networks.NSFin
variable {I : Finset BitIdx} {j : ℕ}

structure Fin4 (c : FinAddOneImpVarT I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : CMFieldProperties I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logImageCMFieldProperties (c.Y i.castSucc) I j - logImageCMFieldProperties (c.Y i.succ) I j
  fn225 : ∀ m ω ω', ω.fn225 (c.Y m) = ω'.fn225 (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_eq_gt_logImage (I : Finset BitIdx) (Y : VarT BitIdx) :
    Tendsto (fun j => logImageCMFieldProperties Y I j / 2 ^ j) atTop (𝓝 (entropy I Y)) := by
  obtain ⟨C, hC⟩ := of_exists_varT I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (entropy I Y)]
  exact hC Y j hj

theorem eq181 (c : FinAddOneImpVarT I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (Fin4 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (Fin4 c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := eq339 hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendsto_eq_gt_logImage I _).sub (tendsto_eq_gt_logImage I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem mul_zero_mem_convexHull {S : Set Plane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem zero_plane_eq_zero2 {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : Plane) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace Fin4
variable {c : FinAddOneImpVarT I} {n : Fin c.q → ℕ} (R : Fin4 c j n) {x : VarPath BitIdx} {ξ : Fin c.q → ℝ}
include R

theorem logImage_eq_sum_fin (m : Fin (c.q + 1)) :
    logImageCMFieldProperties (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, logImage_top_eq_zero]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem logRatio_eq_logRatio_mul_mul (h : c.Struct34 x ξ) : logRatioDivMul x I j = logRatio j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), logImageCMFieldProperties (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.logImage_eq_sum_fin]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [logRatioDivMul, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem eqOption_pullback_eqOption (h : c.Struct34 x ξ) (hx : x.IsTame) : ((eqOptionFin n j ξ).pullback R.e).Eq16 (eqOptionExistsMemAbbrev I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ existsMemZeroFilter x := fun i hi =>
    h.mem15 (memZero_existsMem hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((oneEq_eqOption_eq_gt n j ξ).pullback R.e).aux23 (oneEq_eqOption_eq_gt_rec_eq_gt I j x (existsMemZeroFilter x)) ?_ (neg_le_neg (R.logRatio_eq_logRatio_mul_mul h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (zero_plane_eq_zero2 hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (zero_plane_eq_zero2 hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have h6 : ω.fn225 (x (ξ i)) = ω'.fn225 (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at h6
        exact (R.fn225 m ω ω').1 h6 i ((hle i).2 le_rfl)

theorem eqOption_existsFintype_eqOption_pullback (h : c.Struct34 x ξ) : (eqOptionExistsMemAbbrev I j x).ExistsFintypeImpFintypeImp ((eqOptionFin n j ξ).pullback R.e) := by
  classical
  have h6 : ∀ t ∈ existsMemZeroFilter x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (existsMem_subset h.memZero_image_filter_zero ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨existsMemZeroFilter x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * logRatio j, 0], ?_, ?_⟩
  · refine (oneEq_eqOption_eq_gt_rec_eq_gt I j x (existsMemZeroFilter x)).aux23 (((oneEq_eqOption_eq_gt n j ξ).pullback R.e).eq18 _ _ _) ?_
      (neg_le_neg (R.logRatio_eq_logRatio_mul_mul h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (h6 t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * logRatio j, 0] : Plane)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (h6 t t.2).1
        change ω.fn225 (x t) = ω'.fn225 (x t)
        rw [hm, R.fn225]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * logRatio j, 0] : Plane)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      mul_zero_mem_convexHull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (h6 t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((oneEq_eqOption_eq_gt n j ξ).pullback R.e).eq270 hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem statement_eq (h : c.Struct34 x ξ) (hx : x.IsTame) : Pred26 (eqOptionExistsMemAbbrev I j x) ((eqOptionFin n j ξ).pullback R.e) :=
  ⟨R.eqOption_existsFintype_eqOption_pullback h, (R.eqOption_pullback_eqOption h hx).existsFintype5⟩

end Fin4

section glue
variable {q q' : ℕ}

def fn43 {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem finSumFinEquiv_eq_elim {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    fn43 f g (finSumFinEquiv p) = Sum.elim f g p := by rw [fn43, Equiv.symm_apply_apply]

theorem smul_eq_smul6 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • fn43 f g = fn43 (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, finSumFinEquiv_eq_elim] <;> rfl

theorem sum_eq_sum_finSumFinEquiv (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def eqGt2 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (fn43 n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem eqGt_eq_eqGt_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    eqGt2 n n' ω i = eqGt2 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem eqOption_mul_eqOption_field_eqv_eqOption_field (j : ℕ) (ξ : Fin q → ℝ) (field47 : Fin q' → ℝ) :
    ((eqOptionFin n j ξ).mul (eqOptionFin n' j field47)).Eqv ((eqOptionFin (fn43 n n') j (fn43 ξ field47)).pullback (eqGt2 n n')) := by
  have h₁ := (oneEq_eqOption_eq_gt n j ξ).mul (oneEq_eqOption_eq_gt n' j field47)
  have h₂ := (oneEq_eqOption_eq_gt (fn43 n n') j (fn43 ξ field47)).pullback (eqGt2 n n')
  have hw : ((eqOptionFin n j ξ).mul (eqOptionFin n' j field47)).field7 = (eqOptionFin (fn43 n n') j (fn43 ξ field47)).field7 := by
    simp only [LabelledNetwork.mul, eqOptionFin, sum_eq_sum_finSumFinEquiv (q := q) (q' := q'), finSumFinEquiv_eq_elim, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((eqOptionFin (fn43 n n') j (fn43 ξ field47)).pullback (eqGt2 n n')).d (some (finSumFinEquiv p)) =
      ((eqOptionFin n j ξ).mul (eqOptionFin n' j field47)).d (p.map some some) := fun p => by
    change (!₂[fn43 ξ field47 (finSumFinEquiv p) * logRatio j, 0] : Plane) = _
    rw [finSumFinEquiv_eq_elim]
    cases p <;> rfl
  refine ⟨h₁.aux23 h₂ ?_ hw.le ?_, h₂.aux23 h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((eqGt2 n n').injective (hω none rfl))
    · have := (eqGt_eq_eqGt_iff n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((eqGt2 n n').injective (hω none rfl))
    · have := (eqGt_eq_eqGt_iff n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (eqGt2 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (eqGt_eq_eqGt_iff n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem Fin4.pred_eqOption_mul_eqOption {I' : Finset BitIdx} {c : FinAddOneImpVarT I} {c' : FinAddOneImpVarT I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : Fin4 c j n) (R' : Fin4 c' j n') {x x' : VarPath BitIdx} {ξ : Fin c.q → ℝ} {field47 : Fin c'.q → ℝ}
    (h : c.Struct34 x ξ) (h' : c'.Struct34 x' field47) (hx : x.IsTame) (hx' : x'.IsTame) :
    ∃ e, Pred26 ((eqOptionExistsMemAbbrev I j x).mul (eqOptionExistsMemAbbrev I' j x')) e ∧
      Pred26 e ((eqOptionFin (fn43 n n') j (fn43 ξ field47)).pullback ((R.e.prodCongr R'.e).trans (eqGt2 n n'))) :=
  ⟨_, (R.statement_eq h hx).mul (R'.statement_eq h' hx'), ((eqOption_mul_eqOption_field_eqv_eqOption_field n n' j ξ field47).1.pullback (R.e.prodCongr R'.e)).existsFintype5,
    ((eqOption_mul_eqOption_field_eqv_eqOption_field n n' j ξ field47).2.pullback (R.e.prodCongr R'.e)).existsFintype5⟩

end CoreLib.Networks.NSFin

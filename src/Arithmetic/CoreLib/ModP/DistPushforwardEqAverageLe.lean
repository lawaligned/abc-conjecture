module

public import Arithmetic.CoreLib.ModP.AlmostAllMulLamInvOne
public import Arithmetic.CoreLib.ModP.BoxAddOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

theorem pow_add_pow_le_pow_add {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_le_mul {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem dist_pushforwardEq_average_le (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.pushforwardEqRes P y.average2) a ≤ |y.average| + dist (A.pushforwardEqRes P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((pushforwardEq P _ _).trans_eq (dist_average_eq_abs_average_abs (L := A.M.Sub Unit) A.mass y)) _)

theorem abs_nrm_sub_nrm_abs_le_dist {P : Nat.Primes} {lam η : ℝ} (S : Struct63 (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |nrm y - nrm x| ≤ dist (A.pushforwardEqRes P y) (S.fn271 x) := by
  rw [← (pushforwardEq_average_eq_average P y).2, ← (S.average_eq_average_and x).2]
  exact abs_nrm_sub_nrm _ _

theorem aux373 (hA : Struct65 d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).average| ≤ 2) :
    let h := (fn159 z R hf hz).eq20 (oneNamespaceGlobalSystem (Q, 1))
    |h.average| ≤ 2 * k ∧ IsRat d h.average2 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := pred_oneNamespace_one (fn159 z R hf hz) (fun _ => rfl) hQ
  have e : (fn159 z R hf hz).eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem (Q, 1)) = h := ProjLine.Data2.eq502 _ off
  have mean : |h.average| ≤ 2 * k := by
    rw [← e, ProjLine.Data2.average_eq_sum_average _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_mul hm).trans_eq (mul_comm _ _))
  have eq_add : (fn159 z R hf hz).eq_add = k * R := by simp [ProjLine.Data2.eq_add, fn159, eq42]
  have range : StepSubEq h (k * R) := by
    have := (stepEq_one_iff_integralIn.2 ((fn159 z R hf hz).integralIn13 off.1)).2
    rwa [e, eq_add, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.average2 hA (GlobalSystem.rangeStep2 _ hf _) range).mono (by linarith) le_rfl⟩

theorem sqrt_logRatio_invPow_div (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in abs5, √(logRatio s.invPow) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.invPow s.lam * (√(logRatio s.invPow) / (16 * √n * √s.t)) ∧ s.invPow ≤ 1 / √s.t := by
  filter_upwards [zero_invPow_lam, inv_div_le_sqrt, mul_pow_le_lam (768 * √n) (κ + 2), aux494] with s hw ⟨w₁, w₂⟩ hl ⟨ht, x5, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(logRatio s.invPow) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.divLe
  · calc s.invPow = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure ImpImp5 (d : DegreeFn A) {s : Sc} (𝒮 : fn2 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : Omega → ℤ
  Y : Omega → ℤ
  loc3 : Loc X
  loc4 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  isRatAddOne : IsRat d y₁ (s.t + 1) D₁
  isRatAddOne2 : IsRat d y₂ (s.t + 1) D₂
  eqGtAddOne2 : Eq20 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.addOne2 j α) X
  lift₂ : Eq20 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → Ren
  E₁ : ∀ p : PrimeWindow C₀ s.J, Omega → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeWindow C₀ s.J, Omega → ZMod ((p.1 : ℕ) ^ n)
  isUniform : ∀ p, IsUniform (paired (E₁ p) (E₂ p))
  hat : ∀ p v, IsUniformEqGtAnd s (addMul (E₁ p) (E₂ p) (fn144 k v)) (permute (g v) X) ∧ IsUniformEqGtAnd s (E₂ p) (permute (g v) Y)

abbrev ImpImp5.x {s : Sc} {𝒮 : fn2 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : ImpImp5 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeWindow C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := fn225 (𝒮 p).T j α (addMul (U.E₁ p) (U.E₂ p) (fn144 k v)) (U.E₂ p)

variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aux131 : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : ImpImp5 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.RangeStepFinite (z v)) ∧ (∀ v, ProjLine.IntegralIn (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).average| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.invPow s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      AlmostAll (ε₁ + ε₂ + s.lamInvPow 1) fun p => ∀ v,
        dist (A.pushforwardEqRes p.1 (z v)) ((𝒮 p).fn271 (U.x p v)) ≤ lo s.invPow s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', x2⟩ := of_exists_abs hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [x2, zero_invPow_lam, le_lam 0] with s x2 hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h6 h8
  obtain ⟨z, R, fin, int, hR, mean, hD, imp2⟩ := x2 _ _ _ _ U.isRatAddOne U.isRatAddOne2 h6 h8
  refine ⟨fun v => U.g v • z, R, fun v => fin.eqEq9 _, fun v => stepEq_one_iff_integralIn.1
    ((stepSub_imp_stepSub_smul (U.g v)).2 (stepEq_one_iff_integralIn.2 int)), hR, fun v => by rwa [(smul_lawOn_eq_lawOn _ _).2], ?_, ?_⟩
  · exact sum_le_mul fun v => (d.eqEq_eq5 (U.g v) fin).trans_le hD
  · refine ((U.eqGtAddOne2.eq_gt_and U.lift₂).eq_gt_and imp2).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [pushforwardEq_smul_eq_smul_pushforwardEq]
    refine dist_smul2 (𝒮 p) hj hα U.loc3 U.loc4 (fun E E' hE h10 => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [fn225, Struct63.smul_eq_smul43, Struct63.eq539]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.invPow s.lam := by linarith [hw.divLe]
    gcongr
    exacts [h₁ E hE, h₂ E' h10]

theorem and14 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ImpImp5 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.invPow s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (nrm h * (∑ v, a v - nrm h))) ∧
      AlmostAll (ε₁ + ε₂ + 3 * s.lamInvPow 1) fun p => (∀ v, k * |a v - nrm (U.x p v)| ≤ k * (lo s.invPow s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.pushforwardEqRes p.1 h) ((𝒮 p).fn271 (eqGt5 p.1 (fn144 k) (U.x p) Q)) ≤ k * (lo s.invPow s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, x2⟩ := aux131 (n := n) hA h₀
  obtain ⟨c₂, h10⟩ := one_abs hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [x2, h10, almostAll_mul_lamInv_one (n := n) hA h₀ C₁, zero_invPow_lam, mul_lam_pow_le 1 c₁, mul_lam_pow_le 2 2, aux494, le_lam 4]
    with s x2 h10 x5 hw hc₁ x6 ⟨_, _, h9⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk h11 hQ x3 hα h6 h8
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have tendstoAtTop : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.invPow s.lam := by linarith [hw.divLe]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ tendstoAtTop two_ne_zero
  have h14 : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ tendstoAtTop (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, imp2⟩ := x2 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h6.trans h14) (h8.trans h14)
  obtain ⟨x7, x4⟩ := aux373 hA hf hz hQ mean
  have h10 := h10 (fn159 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (h11.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have x5 := x5 𝒮 z R Q hf hz hQ h11 hR x3 (hD.trans <|
    calc k * (lo s.invPow s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.invPow s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => nrm (z v).average2, x4.mono ?_ (h10.trans ?_),
    (imp2.eq_gt_and x5).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact h11.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.invPow s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.invPow s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (pow_add_pow_le_pow_add (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, nrm (z v).average2 - _)) + _ ≤ _
    linarith
  · have := (abs_nrm_sub_nrm_abs_le_dist (𝒮 p) _ _).trans ((dist_pushforwardEq_average_le p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_pushforwardEq_average_le p.1 _ _).trans (add_le_add x7 (h₂ (U.x p))), sum_le_mul h₁]

theorem isRat_lam_pow_add (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ImpImp5 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(logRatio s.invPow) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.fn75 * Real.log Q + s.lam ^ C') ∧
      AlmostAll (ε₁ + ε₂ + 3 * s.lamInvPow 1) fun p => dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271
        ((𝒮 p).T.addOne2 j (α - 1 / k) (addMul (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.addOne2 j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.lamInvPow 1 + 2 * s.invPow * √(logRatio s.invPow) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', x5⟩ := and14 (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [x5, sqrt_logRatio_invPow_div hn κ, zero_invPow_lam, mul_pow_le_lam 2 κ, aux494, le_lam 4, zero_lt25 h₀]
    with s x5 ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, h9⟩ hl x6 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk h10 hQ x3 hα hα' hε h6 h8
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.invPow s.lam := by linarith [hw.divLe]
  have one : 1 ≤ k * lo s.invPow s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : PrimeWindow C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (h10.trans hκ).trans (h9.trans (this.trans p.2.1))
  obtain ⟨h, a, x4, good⟩ := x5 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (h10.trans hκ) hQ x3
    ⟨by linarith, hα'⟩ h6 h8
  have hti : s.lamInvPow 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealDefAddMul s.invPow s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.invPow s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealDefAddMul, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (x4.smul hA ((k : ℝ≥0) * toNNRealDefAddMul s.invPow s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.lamInvPow 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (zero_le48 U.eqGtAddOne2 x6) (zero_le48 U.lift₂ x6)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.aux355 small x6
    have hβ : k * (lo s.invPow s.lam * (ε₁ + ε₂) + 6) ≤ lo s.invPow s.lam * √(logRatio s.invPow) / (8 * √n * √s.t) :=
      calc _ = lo s.invPow s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.invPow s.lam * (√(logRatio s.invPow) / (16 * √n * √s.t)) +
            lo s.invPow s.lam * (√(logRatio s.invPow) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := mul_sum_sub_le hw (by linarith) hj hk (hkp p) hα hα' (U.isUniform p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((abs_nrm_sub_nrm_abs_le_dist (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.fn75]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [GlobalSystem.pushforwardEq_smul_eq_smul]
    refine dist_ge_zero_mul (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.isUniform p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.invPow s.lam * (12 * s.lamInvPow 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.divLe
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end CoreLib.ModP.NSImpImp2

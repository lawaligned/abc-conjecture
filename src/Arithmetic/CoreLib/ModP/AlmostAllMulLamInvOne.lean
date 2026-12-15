module

public import Arithmetic.CoreLib.ModP.DistGeZeroMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

theorem mulPow_le_mul_pow {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    mulPowMul C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc mulPowMul C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold mulPowMul; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem pred_oneNamespace_one {k : ℕ} (E : GlobalSystem.Data2FinImpMatrixFin A k) (hg : ∀ v, E.field40 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.Pred49 (oneNamespaceGlobalSystem (Q, 1)) :=
  pred_one4 E.toData2 (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem oneNamespace_one_le_sum (hA : Struct65 d C) {k : ℕ} (E : GlobalSystem.Data2FinImpMatrixFin A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.field40 v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.eq20 (oneNamespaceGlobalSystem (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.eq20 (oneNamespaceGlobalSystem (Q, 1))).average2 * (∑ v, nrm (E.z v).average2 - nrm (E.eq20 (oneNamespaceGlobalSystem (Q, 1))).average2)) +
      (k + 1) * mulPowMul C k R E.H := by
  obtain ⟨main, x4, -⟩ := hA.dataFin2 E R (Q, 1) (.triv A) hR isCoprime_one_right (pred_oneNamespace_one E hg hQ)
    (by simp [GlobalSystem.Struct24.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have x5 : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [GlobalSystem.Data2FinImpMatrixFin.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => x4 v
  rw [x5] at main
  simp only [d.subSum_triv_eq, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem one_abs (hA : Struct65 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ {k : ℕ} (E : GlobalSystem.Data2FinImpMatrixFin A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.field40 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.eq20 (oneNamespaceGlobalSystem (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.eq20 (oneNamespaceGlobalSystem (Q, 1))).average2 * (∑ v, nrm (E.z v).average2 - nrm (E.eq20 (oneNamespaceGlobalSystem (Q, 1))).average2)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [le_lam (8 * C), le_lam 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (oneNamespace_one_le_sum hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ mulPowMul C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold mulPowMul
    positivity
  calc (k + 1) * mulPowMul C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact mulPow_le_mul_pow hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring

def fn159 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.RangeStepFinite (z v)) (hz : ∀ v, ProjLine.IntegralIn (z v) R) :
    GlobalSystem.Data2FinImpMatrixFin A k where
  toData2 := eq42 (fun v w h => by simpa [fn144, Fin.ext_iff] using h) z R hz
  field40 v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include h₀

theorem one_one5 (C₁ : ℝ) : ∀ᶠ s : Sc in abs5, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    AlmostAll (s.lamInvPow 1) fun p : PrimeWindow C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [pow_le6 h₀, le269 (2 * C₁ + 2), mul_lam_pow_le 1 2, aux494] with s hn hC h2 ⟨ht, x2, h6⟩ k Q hQ hk x3
  have hl : 0 < s.lam := by linarith
  have tendstoAtTop : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, AlmostAll (s.lamInvPow 2) fun p : PrimeWindow C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine AlmostAll.not_dvd (by omega) ?_
    have fn94 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h6)
    have h8 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.lamInvPow 2 * s.J ^ 9 := by
      rw [Sc.lamInvPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ tendstoAtTop (by norm_num)
    have h₃ : 0 ≤ s.lamInvPow 2 := by unfold Sc.lamInvPow; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.lamInvPow 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (AlmostAll.almostAll_mul_eq_gt one).mono ?_ fun _ h => h
  calc k * s.lamInvPow 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.lamInvPow; gcongr
    _ = s.lamInvPow 1 := by unfold Sc.lamInvPow; field_simp

include hA
theorem of_exists_abs : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.RangeStepFinite z ∧ ProjLine.IntegralIn z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.average| ≤ 2 ∧ d.D z ≤ lo s.invPow s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      AlmostAll (s.lamInvPow 1) fun p : PrimeWindow C₀ s.J => ∀ a b, dist (A.pushforwardEqRes p.1 z) (toNNRealDefAddMul s.invPow s.lam • (a ⊞₂ b)) ≤
        lo s.invPow s.lam * (dist (A.pushforwardEqRes p.1 y₁) a + dist (A.pushforwardEqRes p.1 y₂) b) + 3 := by
  obtain ⟨C', h8⟩ := isRat_add_add_abs hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [h8, zero_invPow_lam, mul_pow_le_lam 8 1, aux494] with s h8 hw h9 ⟨ht, x2, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ x4 x5
  rw [pow_one] at h8 h9
  have hlo : 0 ≤ lo s.invPow s.lam := by linarith [hw.divLe]
  have e : (toNNRealDefAddMul s.invPow s.lam : ℝ) = lo s.invPow s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, x6⟩ := h8 y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) x4 x5
  obtain ⟨z, fin, fn130, hD, imp2, mean⟩ := (hw₀.smul hA (toNNRealDefAddMul s.invPow s.lam)).aux26 hA one_pos
    (Nat.le_ceil (toNNRealDefAddMul s.invPow s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, stepEq_one_iff_integralIn.1 fn130, ?_, by simpa using mean, e ▸ hD, x6.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.invPow s.lam * s.lamInvPow 1 ≤ 1 := by
      rw [Sc.lamInvPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (pushforwardEq p.1 _ _).trans imp2
    rw [GlobalSystem.pushforwardEq_smul_eq_smul] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (dist_dist2 _ _ a b))
    have h₅ := dist_triangle (A.pushforwardEqRes p.1 z) (toNNRealDefAddMul s.invPow s.lam • A.pushforwardEqRes p.1 w) (toNNRealDefAddMul s.invPow s.lam • (a ⊞₂ b))
    rw [MetricCone.dist_smul_eq_mul_dist, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem almostAll_mul_lamInv_one (C₁ : ℝ) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    AlmostAll (2 * s.lamInvPow 1) fun p => ∀ x, dist (A.pushforwardEqRes p.1 ((fn159 z R hf hz).eq20 (oneNamespaceGlobalSystem (Q, 1))))
      ((𝒮 p).fn271 (eqGt5 p.1 (fn144 k) x Q)) ≤ ∑ v, dist (A.pushforwardEqRes p.1 (z v)) ((𝒮 p).fn271 (x v)) + 1 := by
  filter_upwards [dist_pushforwardEq_one_oneNamespace_of_abs hA h₀ 5, one_one5 h₀ C₁, zero_lt_invPow_and_antitone_invPow_and, aux494]
    with s x4 hdvd ⟨_, _, _, anti⟩ ⟨ht, x2, h6⟩ 𝒮 k z R Q hf hz hQ hk hR x3 hD
  have hl : 2 ≤ s.lam := ht.trans x2
  have eq_add : ((fn159 z R hf hz).eq_add : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (fn159 z R hf hz).eq_add = k * R := by simp [ProjLine.Data2.eq_add, fn159, eq42]
    rw [this, Nat.cast_mul]
    gcongr
  have x4 := x4 (fn159 z R hf hz) (eq_add.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (x4.eq_gt_and (hdvd k Q hQ hk x3)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h6.trans (this.trans p.2.1))
    let D := eq42 (M := (A.res p.1).M) (injective_eq _ p.1 hkp) (fun v => A.pushforwardEqRes p.1 (z v)) R
      fun v => GlobalSystem.integralIn_pushforwardEq _ (hz v)
    have off : D.Pred49 ((Q : ℤ), (1 : ℤ)) := pred_one4 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := dist2 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.lamInvPow 5 ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((fn159 z R hf hz).H : ℝ) * (fn159 z R hf hz).eq_add ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end CoreLib.ModP.NSImpImp2

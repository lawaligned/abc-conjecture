import Arithmetic.E.Lifting.Lifts
import Arithmetic.E.Lifting.DefGlobal4
import Arithmetic.CoreLib.ModP.Lemmas15
import Arithmetic.CoreLib.ModP.DistPushforwardEqAverageLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144 fn225 fn159)
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

namespace DefPredImpDefGlobalImpDefGlobal

theorem eq_add_div (t : ℝ) : (fn20 t : ℝ) = 2 + (fn122 t : ℝ) / 2 := by
  simp [fn20]

theorem le72 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((fn122 t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (fn122 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem sum_fin_add_mul (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (fn71 v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, DefGlobalSystemDegreeFn8.sum_add_add_div]
  simp
  ring

theorem mul_sub_le_mul {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem mul_add_div_mul {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem mul_mul2 {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (h14 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR h14 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem mul_add_pow_le {T c l J D₁ D₂ : ℝ} (h6 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (h8 : D₁ ≤ J ^ 2 / 2) (h9 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (h10 : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have h11 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have tendstoAtTop : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans h10
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right tendstoAtTop (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have h14 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem le_mul_add_mul_add_pow {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h14 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := NSImpImp2.pow_add_pow_le_pow_add hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h14
  have x2 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end DefPredImpDefGlobalImpDefGlobal

open DefPredImpDefGlobalImpDefGlobal in
theorem defPred3 : DefPredImpDefGlobalImpDefGlobal := by
  intro le_mul_pow_mul_and fn127 red lines sub5 x2 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ x3 he₁ he₂ h8 h9
  obtain ⟨hT, x4, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ fn284 s := (Arithmetic2.NSDef.le204 le_rfl).trans hT
  have hl : fn284 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans x4
  have t1 : (1 : ℝ) ≤ fn284 s := by linarith
  have h14 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.zero_invPow_lam s hW.ok
  have x5 := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.zero_lt25 (C₀ := 10) le_rfl) s hW.ok
  have h10 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.le5; omega)).trans hbe
  have h11 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have tendstoAtTop : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((fn122 (fn284 s) + 2 : ℕ) : ℝ) ≤ s.lam := le72 ht hl
  have hk' : (fn122 (fn284 s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have h6 : (fn20 (fn284 s) : ℝ) = 2 + (fn122 (fn284 s) : ℝ) / 2 := eq_add_div _
  have h15 : (0 : ℝ) ≤ fn122 (fn284 s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (invPow s) s.lam := hw.divLe
  have h16 : lo (invPow s) s.lam ≤ s.lam := hw.lo_le
  have h17 : 1 ≤ (fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam := by rw [h6]; nlinarith
  obtain ⟨y, z, R, r, hR, fn94, hDz, imp2⟩ := fn127 U hA hW hj h8 h9
  choose hf hz h18 hy hzy h19 using fn94
  have x6 : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (mul_add_pow_le (by rw [h6]; positivity)
    (by rw [h6]; linarith) (by linarith) h16 h8 h9 (by linarith) h10)
  have h20 := red z R Q hf hz hA hW.ok hQ hk hR x3 x6
  obtain ⟨h22, h24⟩ := NSImpImp2.aux373 hA hf hz hQ h18
  obtain ⟨_, rfl, x7⟩ := Arithmetic2.NSDef.one_abs hA 2
  have h25 : ((fn122 (fn284 s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := Arithmetic2.NSDef.of_abs_iff.1 x7 s hW.ok (fn159 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl h25 hR
  generalize (fn159 z R hf hz).eq20 (oneNamespaceGlobalSystem (Q, 1)) = h₀ at h22 h24 hhf h20
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (nrm h₀.average2 * (∑ v, nrm (z v).average2 - nrm h₀.average2)) + s.lam ^ 15
    at hhf
  push_cast at h22
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (NSImpImp2.zero_le48 U.eqGtAddOne2 x5) (NSImpImp2.zero_le48 U.lift₂ x5)
  have h26 : invPowDefDef s 5 ≤ 10⁻¹ := by
    have h1 : (fn284 s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.lamInvPow 1 ≤ 10⁻¹ := by
    rw [Sc.lamInvPow, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, h27, x8⟩ := (imp2.eq_gt_and h20).aux355 (by linarith) x5
  have x9 := le_mul_pow_mul_and hW p
  have h28 : ε₁ + ε₂ ≤ 2 * (fn284 s)⁻¹ ^ 5 := by
    have h29 : invPowDefDef s 5 = (fn284 s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, x10, x11⟩ := x2 x9 hj hε0 h28
  have x12 := (lines (𝒮 p) x9 hj (U.isUniform p)).2
  have h30 := sub5 (r := r) (r₀ := 2) (fun v => A.pushforwardEqRes p.1 (y v)) (fun v => A.pushforwardEqRes p.1 (z v).average2) (Q : ℤ)
    x9 hν x12 x10 fun v => ⟨(pushforwardEq_average_eq_average p.1 (y v)).2.trans (hy v), (h27 v).trans (by linarith),
      (pushforwardEq_average_eq_average p.1 _).1.trans (RFiltration.average_eq_zero5 (totalOf_sub_unit_eq2 A) _),
      by rw [← GlobalSystem.pushforwardEq_smul_eq_smul]; exact (pushforwardEq p.1 _ _).trans (h19 v)⟩
  have hr : r ≤ mulSqrtMulAddOne (invPow s) s.lam j + (lo (invPow s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : nrm (A.pushforwardEqRes p.1 (y 0)) ≤ dist (A.pushforwardEqRes p.1 (y 0)) ((𝒮 p).fn271 (U.x p 0)) + nrm ((𝒮 p).fn271 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : nrm ((𝒮 p).fn271 (U.x p 0)) = mulSqrtMulAddOne (invPow s) s.lam j := (x12 _).1
    rw [(pushforwardEq_average_eq_average p.1 (y 0)).2, hy 0] at h1
    linarith [h27 0]
  have hS : ∑ v, nrm (z v).average2 ≤ 2 * ((fn122 (fn284 s) : ℝ) + 2) + (2 + (fn122 (fn284 s) : ℝ) / 2) * r := by
    rw [← sum_fin_add_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : nrm (z v).average2 ≤ dist (z v).average2 (fn71 v • y v) + nrm (fn71 v • y v) := dist_triangle _ _ _
    rw [nrm_smul_eq_mul_nrm, hy v] at h1
    linarith [h19 v]
  have hza : ∑ v, dist (A.pushforwardEqRes p.1 (z v)) (A.pushforwardEqRes p.1 (z v).average2) ≤ 2 * ((fn122 (fn284 s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (NSImpImp2.dist_pushforwardEq_average_le p.1 _ _).trans (by rw [dist_self]; linarith [h18 v])
  have hD := (NSImpImp2.dist_pushforwardEq_average_le p.1 h₀ _).trans (add_le_add h22 ((x8 fun v => A.pushforwardEqRes p.1 (z v).average2).trans
    (add_le_add hza le_rfl)))
  have h33 : nrm (eqGt5 p.1 (fn144 _) (fun v => A.pushforwardEqRes p.1 (z v).average2) (Q : ℤ)) ≤
      nrm h₀.average2 + dist (A.pushforwardEqRes p.1 h₀.average2) (eqGt5 p.1 (fn144 _) (fun v => A.pushforwardEqRes p.1 (z v).average2) (Q : ℤ)) := by
    have h1 := dist_triangle (eqGt5 p.1 (fn144 _) (fun v => A.pushforwardEqRes p.1 (z v).average2) (Q : ℤ)) (A.pushforwardEqRes p.1 h₀.average2) 0
    have h2 : dist (A.pushforwardEqRes p.1 h₀.average2) 0 = nrm h₀.average2 := (pushforwardEq_average_eq_average p.1 _).2
    have h3 := dist_comm (eqGt5 p.1 (fn144 _) (fun v => A.pushforwardEqRes p.1 (z v).average2) (Q : ℤ)) (A.pushforwardEqRes p.1 h₀.average2)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, nrm (A.pushforwardEqRes p.1 (z v).average2) = ∑ v, nrm (z v).average2 :=
    Finset.sum_congr rfl fun v _ => (pushforwardEq_average_eq_average p.1 _).2
  rw [hsa] at h30
  have m2 : mulUpperDivSub (fn284 s) (invPow s) s.lam (mulSqrtMulAddOne (invPow s) s.lam j) (lo (invPow s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((fn122 (fn284 s) : ℝ) + 2) =
      mulUpperDivSub (fn284 s) (invPow s) s.lam (mulSqrtMulAddOne (invPow s) s.lam j) (lo (invPow s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold mulUpperDivSub
    ring
  have hdiff : ∑ v, nrm (z v).average2 - nrm h₀.average2 ≤
      mulUpperDivSub (fn284 s) (invPow s) s.lam (mulSqrtMulAddOne (invPow s) s.lam j) (lo (invPow s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ fn20 (fn284 s) := by rw [h6]; positivity
  have h34 : 0 ≤ lo (invPow s) s.lam := by linarith
  have hX : ∑ v, nrm (z v).average2 ≤ fn20 (fn284 s) * (mulSqrtMulAddOne (invPow s) s.lam j + lo (invPow s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [h6]
    have := mul_add_div_mul h15 (show r ≤ mulSqrtMulAddOne (invPow s) s.lam j + lo (invPow s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h35 : 0 ≤ logRatio (invPow s) := by linarith [hw.divLeLogRatio, hw.pos]
  have h36 : (fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam * fn75 s =
      fn20 (fn284 s) * ((1 + 3 / √(fn284 s)) * lo (invPow s) s.lam ^ 2 * logRatio (invPow s)) := by
    rw [Arithmetic2.NSDef.fn75]
    ring
  have hfac : nrm h₀.average2 * (∑ v, nrm (z v).average2 - nrm h₀.average2) ≤ fn20 (fn284 s) * lo (invPow s) s.lam * fn75 s := by
    rw [h36]
    refine mul_sub_le_mul dist_nonneg hT (by have := mul_nonneg h34 hε0; linarith) hX hdiff x11 (by positivity)
  have h37 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.average2, h24.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact mul_mul2 hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact le_mul_add_mul_add_pow le_rfl hDz h37 h17 (by linarith)
  · refine (imp2.eq_gt_and h20).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : fn122 (fn284 s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((h11.trans h10).trans (this.trans q.2.1))
    have hc := NSImpImp2.injective_eq (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [Struct63.eqGt_eq_eqGt_eq _ hc]
    have h4 : ∑ v, dist (A.pushforwardEqRes q.1 (z v)) ((𝒮 q).fn271 (fn71 v • U.x q v)) ≤
        2 * ((fn122 (fn284 s) : ℝ) + 2) + (2 + (fn122 (fn284 s) : ℝ) / 2) * (lo (invPow s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_fin_add_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Struct63.smul_eq_smul43]
      have d1 := dist_triangle (A.pushforwardEqRes q.1 (z v)) (fn71 v • A.pushforwardEqRes q.1 (y v)) (fn71 v • (𝒮 q).fn271 (U.x q v))
      rw [MetricCone.dist_smul_eq_mul_dist] at d1
      have d2 : dist (A.pushforwardEqRes q.1 (z v)) (fn71 v • A.pushforwardEqRes q.1 (y v)) ≤ 2 := by
        rw [← GlobalSystem.pushforwardEq_smul_eq_smul]
        exact (pushforwardEq q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (fn71 v))
      linarith
    have h5 := (NSImpImp2.dist_pushforwardEq_average_le q.1 h₀ _).trans (add_le_add h22 ((h₂ fun v => (𝒮 q).fn271 (fn71 v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [h6]
    have := mul_add_div_mul h15 (le_refl (lo (invPow s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end Arithmetic2.E.Lifting

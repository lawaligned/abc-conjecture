import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.FactorsThruCoordsOn
import Arithmetic.CoreLib.ModP.StepSubAndIntegralStepNe
import Arithmetic.CoreLib.ModP.LowAddMul
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.CoreLib.DegreeFn.DataFinStructMul

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

namespace DefGlobalSystemDegreeFn3

private theorem nrm_smul_eq_nrm {K : Type} [Field K] {W : FieldSystem K} (g : Ren) (x : W.M.F) : nrm (g • x) = nrm x := by
  rw [nrm, nrm, ← dist_smul g x 0, smul_zero_eq_zero3]

private theorem integralIn4 {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {y : M.F} {R : ℝ} (hR : 0 ≤ R)
    (h : StepEqStepMulDiv y 1 R) : ProjLine.IntegralIn y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg, Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def fn6 {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (fn94 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, ProjLine.IntegralIn (z a) (R a)) : ProjLine.Data2 M k where
  g a := castMat K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [castMat, Matrix.det_fin_two]
  field16 a b h e := h (fn94 (by simpa [castMat] using e.symm))
  z := z
  R := R
  int := hz

private theorem injective_eq_gt {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a => ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem pred_one6 {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (fn94 : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, ProjLine.IntegralIn (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (fn6 v fn94 z R hz).Pred49 ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [fn6, ProjLine.Data2.mulSum, castMat, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n k : ℕ} {lam η : ℝ}

private theorem dist_zero_algebraicClosure_zMod (S : Struct63 field54 n lam η) {v : Fin k → ℕ}
    (fn94 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → field54.M.F) (R : Fin k → ℕ)
    (hz : ∀ a, ProjLine.IntegralIn (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) (y : Fin k → S.W.M.F) :
    dist ((fn6 v fn94 z R hz).eq20 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.fn271 (eqGt5 p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.fn271 (y a)) := by
  set D := fn6 v fn94 z R hz
  have hQ : D.Pred49 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    pred_one6 v fn94 z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = ProjLine.ptMatrix ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, fn6, ProjLine.ptMatrix, castMat]
  have e : D.eq20 (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      eqGt5 p (fun a => (v a : ℤ)) D.z 0 := by
    rw [eqGt_eq_one2 p fn94 field54.mass D hg, ← D.eq502 hQ, Int.cast_one]
  rw [e, Struct63.fn271, ← eqGt_eq_gt_eq3 p fn94]
  exact dist_eqGt_le_sum_dist p fn94 _ _ 0

private def eqEq20 {A : GlobalSystem} {k : ℕ} (E : ProjLine.Data2 A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = castMat ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.RangeStepFinite (E.z a)) (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : GlobalSystem.Data2FinImpMatrixFin A k where
  toData2 := E
  field40 a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem isRat_ge_zero_inv {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} (hA : d.Struct65 C) {k R₀ : ℕ} (hk : 0 < k)
    (E : GlobalSystem.Data2FinImpMatrixFin A k) (mapPtInvFunInftyDefOnePoint : E.Pred49 (oneNamespaceGlobalSystem (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).average = μ) (h17 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.eq20 (oneNamespaceGlobalSystem (0, 1))).average2 (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.eq20 (oneNamespaceGlobalSystem (0, 1))).average = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : oneNamespaceGlobalSystem (0, 1) ≠ 0 := mapPtInvFunInftyDefOnePoint.1
  have eq_add : (E.eq_add : ℝ) = k * R₀ := by
    simp [ProjLine.Data2.eq_add, hR]
  have fib := E.eq502 mapPtInvFunInftyDefOnePoint
  have mean : ((k : ℝ≥0)⁻¹ • E.eq20 (oneNamespaceGlobalSystem (0, 1))).average = μ := by
    rw [RFiltration.smul_average_eq_mul, ← fib, ProjLine.Data2.average_eq_sum_average _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : StepSubEq ((k : ℝ≥0)⁻¹ • E.eq20 (oneNamespaceGlobalSystem (0, 1))) R₀ := by
    have := (FintypeZeroIsValidImp.stepSub (E.integralIn13 ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [eq_add]
    push_cast
    field_simp
  have fin := (GlobalSystem.rangeStep2 E.toData2 E.fin (oneNamespaceGlobalSystem (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.average2 hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have h18 : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.dataFin E (0, 1) (isCoprime_zero_left.2 isUnit_one) mapPtInvFunInftyDefOnePoint
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.eq20 (oneNamespaceGlobalSystem (0, 1))) = (k : ℝ)⁻¹ * d.D (E.eq20 (oneNamespaceGlobalSystem (0, 1))) := by
    simpa using d.smul_eq_mul2 (k : ℝ≥0)⁻¹ 0 (E.eq20 (oneNamespaceGlobalSystem (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [h18, eq_add] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem almostAll_mul_add_mul {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (fn94 : Function.Injective v)
    (h17 : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (h6 : 2 * Real.log V ≤ ε * fn98 C₀ J) (hε : 0 ≤ ε) :
    AlmostAll ((k * k + k) * ε) fun p : PrimeWindow C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have h18 : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * fn98 C₀ J := fun m hm h =>
    le_trans (by gcongr) h6
  have pair : ∀ a b : Fin k, AlmostAll ε fun p : PrimeWindow C₀ J => a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact AlmostAll.aux255 hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (fn94 (by exact_mod_cast e))
    refine (AlmostAll.not_dvd hm (h18 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast h17 a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast h17 b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, AlmostAll ε fun p : PrimeWindow C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := h17 a; omega
    refine AlmostAll.not_dvd hm (h18 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((AlmostAll.almostAll_mul_eq_gt fun a => AlmostAll.almostAll_mul_eq_gt (pair a)).eq_gt_and (AlmostAll.almostAll_mul_eq_gt one)).mono (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem fin_eq_fin {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem log_le_mul {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (tendstoAtTop : 1 ≤ J) (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg tendstoAtTop).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem mul_pow_mul_log_le_mul_pow {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t) (h8 : t ^ 6 ≤ l)
    (h9 : 0 ≤ k) (hk : k ≤ 2 * l) (h10 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have relAlgDef : 0 ≤ l := le_trans (by positivity) h8
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) h9
        refine mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ h10 hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem mul_le_pow {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (h8 : t ^ 6 ≤ l) (addOneLePow2 : 10 ^ 6 ≤ l) (h11 : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (h9 : 0 ≤ k) (hk : k ≤ 2 * l) (h10 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have relAlgDef : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) h8
  have h17 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR h10 (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have mulLogAddOneMul : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := h11
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem mul_log_pow_le {t l J N : ℝ} (h8 : t ≤ l) (addOneLePow2 : 10 ^ 6 ≤ l) (h11 : l ^ 20 ≤ J) (h14 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have relAlgDef : 0 < l := by linarith
  have h15 : 1 ≤ J := (one_le_pow₀ (by linarith)).trans h11
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have h6 : Real.log J ≤ l := h14.trans h8
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right h6 (pow_nonneg relAlgDef.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := h11
    _ ≤ J ^ 9 := le_self_pow₀ h15 (by norm_num)
    _ ≤ N := hN

private theorem inv_pow_add_mul {l k : ℝ} (addOneLePow2 : 10 ^ 6 ≤ l) (h9 : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have relAlgDef : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 relAlgDef
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ relAlgDef (by norm_num)]; linarith
  have h17 : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ relAlgDef]; linarith
  have h18 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 = l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem le_pow_sub_add {nu r Y h17 Ψ l t k : ℝ} (h18 : 0 ≤ nu) (h19 : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (addOneLePow2 : 10 ^ 6 ≤ l) (h20 : 4 ≤ t) (h16 : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : h17 ≤ Y) : h17 ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have relAlgDef : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) relAlgDef hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ relAlgDef]
    nlinarith [pow_le_pow_left₀ h19 r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end DefGlobalSystemDegreeFn3

theorem defGlobal (f3 : FieldCharZeroFinSystem) (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp)
    (f4 : FactPrimeNeZero10) : DefGlobalSystemDegreeFn3 := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, x2, -⟩ := d5 hs
  have h17 : (10 : ℝ) ^ 6 ≤ fn284 s := (Arithmetic2.NSDef.le204 le_rfl).trans ok.1
  have h18 : 57 ≤ Arithmetic2.NSDef.Def2.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have h8 : fn284 s ^ 57 ≤ s.lam := ok.pow_le_lam h18
  have h11 : s.lam ^ 530 ≤ s.J := ok.lam_pow_le Arithmetic2.NSDef.Def2.le5
  have h14 : Real.log s.J ≤ fn284 s := ok.2.2.2
  have hC : 198 * C ≤ fn284 s :=
    (Arithmetic2.NSDef.le195 (by linarith only [(inferInstance : Arithmetic2.NSDef.Pred12 C).le, (Arithmetic2.NSDef.Def2.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ fn284 s := le_trans (by norm_num) h17
  have h19 : fn284 s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans h8
  have h20 : fn284 s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans h8
  have h22 : fn284 s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans h19
  have t11 : 11 * fn284 s ≤ s.lam := by nlinarith only [h22, h17, t1]
  have addOneLePow2 : (10 : ℝ) ^ 6 ≤ s.lam := h17.trans h20
  have relAlgDef : 0 < s.lam := by linarith only [addOneLePow2]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [addOneLePow2]
  have h24 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans h11
  have h15 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans h24
  have h25 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans h24
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [addOneLePow2]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans h24
  have h26 : s.J ≤ s.J ^ 10 := le_self_pow₀ h15 (by norm_num)
  have h10 : 0 ≤ R := Pred28.IsRat.zero_le33 st.rat
  obtain ⟨w, h27, x3, x4, x5, x6⟩ := st.rat.aux26 hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have i1 : ProjLine.IntegralIn w R₀ := hR₀ ▸ DefGlobalSystemDegreeFn3.integralIn4 (by linarith only [h10]) x3
  have h28 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [h10])
  set g := (c.box i).g
  have fn225 : ∀ t, ProjLine.IntegralIn (g t • w) R₀ := fun t =>
    stepEq_one_iff_integralIn.1 ((stepSub_imp_stepSub_smul (g t) (δ := 1)).2 (stepEq_one_iff_integralIn.2 i1))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have h29 : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one relAlgDef.le).le.trans (by linarith only [l1])
  have h9 : 0 < k := by exact_mod_cast relAlgDef.trans_le h29
  have h30 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have h33 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans h26)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at h30
      push_cast at h30
      linarith only [h30, pow_pos (by linarith only [h15] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, fn94, h34, h35, x7, h16⟩ := f3 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := nrm w) h9 m0 fn225 (fun t => DefGlobalSystemDegreeFn3.nrm_smul_eq_nrm _ _)
  have h36 : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.field16 hab (by simp [h34, castMat, h])
  have h37 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero h9.ne' m0.ne')
  set Z := DefGlobalSystemDegreeFn3.eqEq20 E v (k * m') h34 (fun a => by rw [h35]; exact h27.eqEq9 _) (fun a => (fn94 a).2) h37 with p3
  have mapPtInvFunInftyDefOnePoint : Z.Pred49 (oneNamespaceGlobalSystem (0, 1)) := ⟨by simp [oneNamespaceGlobalSystem], fun a => by
    have := (fn94 a).1
    simp [Z, DefGlobalSystemDegreeFn3.eqEq20, ProjLine.Data2.mulSum, h34, castMat, oneNamespaceGlobalSystem]
    omega⟩
  have h38 : 2 ≤ s.lam * fn284 s ^ 2 :=
    le_trans (by linarith only [addOneLePow2]) (le_mul_of_one_le_right relAlgDef.le (one_le_pow₀ t1))
  have h39 : (R₀ : ℝ) ≤ 3 * s.lam * fn284 s ^ 2 := by linarith only [h28, hR, h38]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact h33
  have hX := DefGlobalSystemDegreeFn3.mul_le_pow t1 h19 addOneLePow2 h24 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h39
  have h40 := DefGlobalSystemDegreeFn3.log_le_mul (by positivity) hX h15 h14
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    DefGlobalSystemDegreeFn3.mul_pow_mul_log_le_mul_pow C0 hC t1 h19 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) h39 h40
  have h41 : (Z.eq_add : ℝ) = k * R₀ := by simp [ProjLine.Data2.eq_add, Z, DefGlobalSystemDegreeFn3.eqEq20, x7]
  obtain ⟨x8, mean'⟩ := DefGlobalSystemDegreeFn3.isRat_ge_zero_inv hA h9 Z mapPtInvFunInftyDefOnePoint (fun a => x7 a) (B := B) (L := s.lam ^ 4) (μ := w.average)
    (fun a => by show d.D (E.z a) ≤ B; rw [h35]; exact (d.eqEq_eq5 _ h27).trans_le x4)
    (fun a => by show (E.z a).average = w.average; rw [h35]; exact (smul_lawOn_eq_lawOn _ _).2) (by linarith only [x6]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.eq20 (oneNamespaceGlobalSystem (0, 1)) with hy
  have h42 : (Z.eq_add : ℝ) ≤ s.lam ^ 5 := by
    rw [h41]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * fn284 s ^ 2) :=
          mul_le_mul hku h39 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * fn284 s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [addOneLePow2]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have h43 : Real.log (2 * Z.H * Z.eq_add) ≤ s.lam ^ 5 := by
    rw [h41]
    exact h40.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have x9 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [h35]; exact (d.eqEq_eq5 _ h27).trans_le x4
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ h15 (by norm_num)
  have x10 := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.dist_pushforwardEq_one_oneNamespace_of_abs (C₀ := 10) hA le_rfl 5
    (Arithmetic2.NSDef.fn261 (by intro _ _; omega))) s ok Z h42 h43 x9
  have x11 := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.pow_le6 (C₀ := 10) le_rfl) s ok
  have h44 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (fn94 a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans h33
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, addOneLePow2]
      _ = s.J ^ 11 := by ring
  have h45 : 2 * Real.log (s.J ^ 11) ≤ s.lamInvPow 7 * fn98 10 s.J :=
    DefGlobalSystemDegreeFn3.mul_log_pow_le h20 addOneLePow2 h24 h14 x11
  have x12 := DefGlobalSystemDegreeFn3.almostAll_mul_add_mul (C₀ := 10) (J := s.J) h36 (fun a => (fn94 a).1) h44 h45
    (by unfold Sc.lamInvPow; exact pow_nonneg (inv_nonneg.2 relAlgDef.le) _)
  have good := (st.good.eq_gt_and x10).eq_gt_and x12
  have hε : ς + s.lamInvPow 5 + (k * k + k) * s.lamInvPow 7 ≤ ς + 2 * s.lamInvPow 3 := by
    have := DefGlobalSystemDegreeFn3.inv_pow_add_mul addOneLePow2 (Nat.cast_nonneg k) hku
    unfold Sc.lamInvPow
    linarith only [this]
  set Q : PrimeWindow 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ Pred43 (T.low p) c I δ (uo p) with hQ
  set x13 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • eqGt5 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with h46

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have h47 : Ψ ≤ nrm w ^ 2 - nrm ((k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 (0, 1)) ^ 2 + 4 * nrm w ^ 2 / k := by
    rw [hΨ]; exact h16
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have h48 : s.lamInvPow 5 ≤ 1 / 2 := by
    unfold Sc.lamInvPow
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), addOneLePow2]
  have h49 : 0 ≤ s.lamInvPow 5 := by unfold Sc.lamInvPow; exact pow_nonneg (inv_nonneg.2 relAlgDef.le) _
  have h50 : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast h9)
  have h51 : (1 : ℝ) ≤ k := by exact_mod_cast h9
  have absEqStepMul : ∀ p : PrimeWindow 10 s.J, ((dist (A.pushforwardEqRes p.1 u) ((𝒮 p).fn271 (uo p)) ≤ e ∧ Pred43 (T.low p) c I δ (uo p)) ∧
      (∀ E' : ProjLine.Data2 (A.res p.1).M k, Z.EqCastMatAnd p.1 E' → ∀ x : ℤ × ℤ, E'.Pred49 (x.1, x.2) →
        dist (A.pushforwardEqRes p.1 (Z.eq20 (oneNamespaceGlobalSystem x))) (E'.eq20 (x.1, x.2)) ≤ s.lamInvPow 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.pushforwardEqRes p.1 y.average2) ((𝒮 p).fn271 (x13 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      DefGlobalSystemDegreeFn3.injective_eq_gt (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := DefGlobalSystemDegreeFn3.fn6 (M := (A.res P).M) v hc (fun a => A.pushforwardEqRes P (E.z a)) E.R
      (fun a => GlobalSystem.integralIn_pushforwardEq _ (E.int a)) with x14
    have e3 : Z.EqCastMatAnd P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have h52 : dist (A.pushforwardEqRes P w) ((𝒮 p).fn271 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.pushforwardEqRes P u) _).trans (add_le_add ((pushforwardEq P w u).trans (by linarith only [x5])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.pushforwardEqRes P y.average2) (A.pushforwardEqRes P y) ≤ 2 := by
        refine (pushforwardEq P _ _).trans ?_
        rw [show y.average2 = y.aux30 (-y.average) from rfl, RFiltration.dist_aux_eq_abs (totalOf_sub_unit_eq2 A), abs_neg, mean']
        linarith only [x6]
      have p4 : E'.Pred49 (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        DefGlobalSystemDegreeFn3.pred_one6 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' e3 (0, 1) p4
      have f2 := DefGlobalSystemDegreeFn3.dist_zero_algebraicClosure_zMod (𝒮 p) hc (fun a => A.pushforwardEqRes P (E.z a)) E.R
        (fun a => GlobalSystem.integralIn_pushforwardEq _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have x15 : ∑ a, dist (A.pushforwardEqRes P (E.z a)) ((𝒮 p).fn271 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.pushforwardEqRes P (E.z a)) ((𝒮 p).fn271 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [h35, pushforwardEq_smul_eq_smul_pushforwardEq, Struct63.smul_eq_smul36, _root_.dist_smul]
          exact h52
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.pushforwardEqRes P y) ((𝒮 p).fn271 (x13 p)) ≤ s.lamInvPow 5 + (2 + e) := by
        simp only [h46, hq, ↓reduceIte]
        rw [Struct63.smul_eq_smul43, hy, GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans x15))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [h51])]
        linarith only [this, mul_nonneg (sub_nonneg.2 h51) h49]
      linarith only [dist_triangle (A.pushforwardEqRes P y.average2) (A.pushforwardEqRes P y) ((𝒮 p).fn271 (x13 p)), e1, e2, h48]
    · have h53 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, addOneLePow2]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ h15 (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, h30]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : AlgebraicClosureZModOne P) ≠ ((v a : ℕ) : AlgebraicClosureZModOne P)) →
          dist (A.pushforwardEqRes P ((k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 ((x : ℚ), 1))) ((k : ℝ≥0)⁻¹ • E'.eqGtTheoremPred.eq20 ((x : AlgebraicClosureZModOne P), 1)) ≤
            s.lamInvPow 5 := fun x hx => by
        have p5 : E.Pred49 ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [ProjLine.Data2.mulSum, h34] at h
          simp [castMat] at h
          have : x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have p6 : E'.Pred49 ((((x : ℤ)) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          DefGlobalSystemDegreeFn3.pred_one6 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' e3 ((x : ℤ), 1) p6
        have h54 := p6
        rw [Int.cast_natCast, Int.cast_one] at h54
        simp only [oneNamespaceGlobalSystem, Int.cast_natCast, Int.cast_one] at f
        rw [E.eq502 p5, E'.eq502 h54, GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist]
        exact (mul_le_of_le_one_left dist_nonneg h50).trans f
      have mv := Pred28.dist_smul_pushforwardEq_le P (m := k * m' - 1) h53 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.eqGtTheoremPred.eq20 (x, 1))
        (fun a => ((v a : ℕ) : AlgebraicClosureZModOne P)) hξ
      have h55 := DefGlobalSystemDegreeFn3.fin_eq_fin hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have h56 : dist (g P • A.pushforwardEqRes P w) (A.pushforwardEqRes P w) ≤ 3 * √Ψ + 2 * s.lamInvPow 5 := by
        rw [hΨ, ← h55]
        exact mv
      rw [← Struct63.dist_eq_dist9 (𝒮 p), Struct63.smul_eq_smul36]
      have t1 : dist (g P • (𝒮 p).fn271 (uo p)) (g P • A.pushforwardEqRes P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact h52
      linarith only [dist_triangle4 (g P • (𝒮 p).fn271 (uo p)) (g P • A.pushforwardEqRes P w) (A.pushforwardEqRes P w) ((𝒮 p).fn271 (uo p)),
        dist_comm (A.pushforwardEqRes P w) ((𝒮 p).fn271 (uo p)), t1, h56, h52, h48]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.fn65]⟩
  have h57 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := x2 (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.fn65 n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have h58 : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.fn65]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [h29, addOneLePow2])
  have hlk : (s.eq24 : ℝ) ≤ k := by rw [Sc.eq24, Real.coe_toNNReal _ relAlgDef.le]; exact h29
  have h59 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (h44 a).trans (pow_le_pow_right₀ h15 (by norm_num))
  have h60 : ∀ p, Q p → DependsOnRV (coordsOn I') (x13 p) ∧ Pred43 (T.low p) c I' (δ + 2) (x13 p) := fun p hq => by
    simp only [h46, hq, ↓reduceIte]
    have num := d4 hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      DefGlobalSystemDegreeFn3.injective_eq_gt (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact f4 (T.low p) c i v num.1 num.2.1 h57 h58 le_rfl hmem
      ((st.fix p).mono (NSCondProjCoords.factorsThru_coordsOn sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (NSCondProjCoords.factorsThru_coordsOn sub))) h3 hlk h59 hinj
  have hnorm : nrm y.average2 ^ 2 ≤ nrm u ^ 2 - Ψ + 23 * s.lam * fn284 s ^ 2 := by
    have hy0 : nrm y.average2 ^ 2 ≤ nrm y ^ 2 := by
      rw [RFiltration.nrm_average_pow_eq (totalOf_sub_unit_eq2 A)]
      linarith only [sq_nonneg y.average]
    have h61 : oneNamespaceGlobalSystem (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [oneNamespaceGlobalSystem]
    have h62 : y = (k : ℝ≥0)⁻¹ • E.eqGtTheoremPred.eq20 (0, 1) := by
      rw [hy, h61, E.eq502 (h61 ▸ mapPtInvFunInftyDefOnePoint)]
      rfl
    have hr : nrm w ≤ nrm u + 2 := by
      unfold nrm
      linarith only [dist_triangle w u 0, x5]
    rw [← h62] at h47
    exact DefGlobalSystemDegreeFn3.le_pow_sub_add (zero_le_nrm u) (zero_le_nrm w) hr hu h29 addOneLePow2 (by linarith only [h17]) h47 hy0
  refine ⟨Ψ, y.average2, x13, ⟨x8.mono (by linarith only [h28]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(absEqStepMul p hp).2.1, (h60 p (absEqStepMul p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (absEqStepMul p hp).2.2⟩
  by_cases hq : Q p
  · exact (h60 p hq).1
  · simp only [h46, hq, ↓reduceIte]
    exact fun h _ => smul_zero_eq_zero3 h

end Arithmetic2.E.NSIsUniformP

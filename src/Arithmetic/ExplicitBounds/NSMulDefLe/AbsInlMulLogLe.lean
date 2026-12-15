import Arithmetic.ExplicitBounds.NSMulDefLe.UnitFinAbbrev

noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma log_le_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma zero_lt_mulDef (hk : 1 ≤ k) : (0 : ℝ) < mulDefMulDef k := by
  unfold mulDefMulDef; exact_mod_cast (show 0 < 4 * k by omega)

private lemma zero_lt_mulAdd (hk : 1 ≤ k) : (0 : ℝ) < mulAddOneMulPow n k := by
  unfold mulAddOneMulPow; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma zero_lt_log_and {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (tendstoAtTop : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h6 : (q : ℝ) ≤ 2 * (mulDefMulDef k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ oneDivMulPowDef k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at tendstoAtTop; linarith
  have h8 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h18 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ h8
  have h19 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ h8 (by norm_num)
  have h20 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ h8 (by norm_num)
  have h22 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h24 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have h25 : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left h20 h22]
  have hm1 : 1 ≤ m := by nlinarith
  have h26 : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have h27 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have h28 : (mulDefMulDef k : ℝ) = 4 * k := by unfold mulDefMulDef; push_cast; ring
  have h29 : 0 < (mulDefMulDef k : ℝ) * J := mul_pos (zero_lt_mulDef hk) (by linarith)
  have hW : (mulDefMulDef k : ℝ) * J ≤ J * J := by
    rw [h28]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h9 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((mulDefMulDef k : ℝ) * J) ^ 10) := Real.log_le_log h9 h6
      _ = Real.log 2 + 10 * Real.log ((mulDefMulDef k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h29.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_mul_sqrt (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have h10 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * h27
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [oneDivMulPowDef, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma div_mulAdd_le_divMul {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (tendstoAtTop : 0 ≤ J)
    (hr : (0 : ℝ) < mulAddOneMulPow n k) :
    J / mulAddOneMulPow n k ≤ divMulLog n k q J * Real.log q ∧
      (divMulLog n k q J : ℝ) * Real.log q ≤ J / mulAddOneMulPow n k + Real.log q := by
  have h0 : 0 ≤ J / ((mulAddOneMulPow n k : ℝ) * Real.log q) := by positivity
  have he : J / ((mulAddOneMulPow n k : ℝ) * Real.log q) * Real.log q = J / mulAddOneMulPow n k := by
    field_simp
  unfold divMulLog
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((mulAddOneMulPow n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / mulAddOneMulPow n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma abs_le_exp_logPlus (x : ℤ) : |(x : ℝ)| ≤ Real.exp (Arithmetic2.logPlus x) := by
  rw [Arithmetic2.logPlus, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma logPlus_eq_log3 {U : ℤ} (h : 0 < U) : Arithmetic2.logPlus U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [Arithmetic2.logPlus, abs_of_pos (by linarith), max_eq_right h1]

private lemma mul_log_le_logPlus {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ Arithmetic2.logPlus U := by
  rw [Arithmetic2.logPlus, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma logPlus_le_mul_log2 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    Arithmetic2.logPlus y ≤ i * Real.log q := by
  rw [Arithmetic2.logPlus, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma pow_log_toNat_le {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma card_le_add_one_pow_card (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma aux510 (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {h11 : ℕ} {J : ℝ} (h14 : 0 < h11)
    (hc : ∀ a, (h11 : ℝ) * Arithmetic2.logPlus (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / h11) * B ^ supEqGtWeightDef w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : Arithmetic2.logPlus (U.coeff d) ≤ J / h11 := by
    rw [le_div_iff₀ (by exact_mod_cast h14)]; linarith [hc d]
  refine mul_le_mul ((abs_le_exp_logPlus _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ supEqGtWeightDef w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma logPlus_le_divMul_mul {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (tendstoAtTop : 0 ≤ J)
    (hr : (0 : ℝ) < mulAddOneMulPow n k) {x : ℤ} {t : ℝ} (h : Arithmetic2.logPlus x ≤ t * J) :
    Arithmetic2.logPlus x ≤ ((divMulLog n k q J * ⌈(mulAddOneMulPow n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (div_mulAdd_le_divMul (n := n) (k := k) (q := q) hL tendstoAtTop hr).1
  calc Arithmetic2.logPlus x ≤ t * J := h
    _ = ((mulAddOneMulPow n k : ℝ) * t) * (J / mulAddOneMulPow n k) := by field_simp
    _ ≤ (⌈(mulAddOneMulPow n k : ℝ) * t⌉₊ : ℝ) * (divMulLog n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma div_mulDef_mul_mulDef (hk : 1 ≤ k) (x J : ℝ) :
    x / mulDefMulDef k * (mulDefMulDef k * J) = x * J ∧
      1 / (4 * (mulDefMulDef k : ℝ)) * (mulDefMulDef k * J) = J / 4 := by
  have := zero_lt_mulDef hk
  constructor <;> field_simp

private lemma le_mulDef_mul (hk : 1 ≤ k) {J : ℝ} (tendstoAtTop : 0 ≤ J) : J ≤ mulDefMulDef k * J :=
  le_mul_of_one_le_left tendstoAtTop (by unfold mulDefMulDef; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma mul_sub_le_mulDef {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (tendstoAtTop : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ mulDefMulDef k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (tendstoAtTop.trans (le_mulDef_mul hk tendstoAtTop))

private lemma mul_le_mul13 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma divMul_mul_log_le {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (tendstoAtTop : 0 ≤ J) (hr : (0 : ℝ) < mulAddOneMulPow n k) (hη : Real.log q ≤ oneDivMulPowDef k * J) :
    (divMulLog n k q J : ℝ) * Real.log q ≤ oneDivMulAdd n k * (mulDefMulDef k * J) := by
  have h := (div_mulAdd_le_divMul (n := n) (k := k) (q := q) hL tendstoAtTop hr).2
  rw [oneDivMulAdd, (div_mulDef_mul_mulDef hk _ _).1]
  linarith [show (1 / (mulAddOneMulPow n k : ℝ) + oneDivMulPowDef k) * J =
    J / mulAddOneMulPow n k + oneDivMulPowDef k * J by ring]

private lemma log_toNat_mul_log {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h15 : Arithmetic2.logPlus U ≤ J / 4) (h16 : Q' * Real.log q ≤ J) (tendstoAtTop : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (mulDefMulDef k : ℝ)) * (mulDefMulDef k * J) ∧
      (Q' : ℝ) * (Arithmetic2.logPlus U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ mulDefMulDef k * J := by
  obtain ⟨h1, h2⟩ := pow_log_toNat_le hq hU
  have a1 := mul_log_le_logPlus (by omega) h1
  have a2 := logPlus_le_mul_log2 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(div_mulDef_mul_mulDef hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (Arithmetic2.logPlus U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h16
    _ ≤ mulDefMulDef k * J := le_mulDef_mul hk tendstoAtTop

private lemma log_toNat_add_one {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h15 : Arithmetic2.logPlus U ≤ J / 4) (hη : Real.log q ≤ oneDivMulPowDef k * J) (tendstoAtTop : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + oneDivMulPowDef k) / mulDefMulDef k * (mulDefMulDef k * J) ∧
      (Q' : ℝ) * (Arithmetic2.logPlus (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ mulDefMulDef k * J := by
  obtain ⟨h1, h2⟩ := pow_log_toNat_le hq hU
  have a1 := mul_log_le_logPlus (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mul_sub_le_mulDef hk tendstoAtTop
    (logPlus_le_mul_log2 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(div_mulDef_mul_mulDef hk _ _).1]
  push_cast
  linarith [show (1 / 4 + oneDivMulPowDef k) * J = J / 4 + oneDivMulPowDef k * J by ring]

private lemma aux507 {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma divMul_add_one_mul {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (tendstoAtTop : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < mulAddOneMulPow n k)
    (hη : Real.log q ≤ oneDivMulPowDef k * J) :
    ((divMulLog n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (mulAddOneMulPow n k : ℝ) + 2 * oneDivMulPowDef k) / mulDefMulDef k * (mulDefMulDef k * J) ∧
      (Q' : ℝ) * (Arithmetic2.logPlus (((q : ℤ) ^ divMulLog n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ divMulLog n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((divMulLog n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ mulDefMulDef k * J := by
  obtain ⟨h1, -⟩ := pow_log_toNat_le hq hU
  have h2 := (div_mulAdd_le_divMul (n := n) (k := k) (q := q) hL tendstoAtTop hr).2
  refine ⟨?_, mul_sub_le_mulDef hk tendstoAtTop
    (logPlus_le_mul_log2 (by omega) (aux507 hU _ _ h1))⟩
  rw [(div_mulDef_mul_mulDef hk _ _).1]
  push_cast
  linarith [show (1 / (mulAddOneMulPow n k : ℝ) + 2 * oneDivMulPowDef k) * J =
    J / mulAddOneMulPow n k + 2 * (oneDivMulPowDef k * J) by ring]

private lemma divMul_mul_supEq_mulDef {Q' h11 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (tendstoAtTop : 0 ≤ J)
    (hr : (0 : ℝ) < mulAddOneMulPow n k)
    (hI : (divMulLog n k q J : ℝ) * Real.log q ≤ oneDivMulAdd n k * (mulDefMulDef k * J))
    (h17 : (Q' : ℝ) * k ^ 2 ≤ J) (h18 : Q' + 1 ≤ h11) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, Arithmetic2.logPlus (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (s3 : Arithmetic2.SmallPoly k h11 J U)
    (hU : 0 < eval z U) :
    ((divMulLog n k q J * supEqGtWeightDef (mulDefSupEq n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (supEqGtWeightDef (mulDefSupEq n k τ) U : ℝ) * oneDivMulAdd n k * (mulDefMulDef k * J) ∧
      (Q' : ℝ) * (Arithmetic2.logPlus ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((divMulLog n k q J * supEqGtWeightDef (mulDefSupEq n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        mulDefMulDef k * J := by
  refine ⟨mul_le_mul13 hI, ?_⟩
  set I := divMulLog n k q J
  set E := supEqGtWeightDef (mulDefSupEq n k τ) U
  have h9 : 0 < q := by omega
  have h19 : (0 : ℝ) < q := by exact_mod_cast h9
  have h14 : 0 < h11 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have h20 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ mulDefSupEq n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos h19 _), Real.log_pow]
    exact (abs_le_exp_logPlus _).trans (Real.exp_le_exp.2 (logPlus_le_divMul_mul hL tendstoAtTop hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (card_le_add_one_pow_card U s3.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have h22 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / h11) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / h11) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((aux510 U z _ hB h20 h14 s3.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / h11 + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / h11) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log h22 h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := mul_log_le_logPlus h9 (pow_log_toNat_le hq hU).1
  rw [logPlus_eq_log3 hU] at h5
  have h10 : Arithmetic2.logPlus ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    logPlus_le_mul_log2 h9 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have h24 : (Q' : ℝ) * (J / h11) ≤ J := by
    have h25 : (0 : ℝ) < h11 := by exact_mod_cast h14
    calc (Q' : ℝ) * (J / h11) ≤ h11 * (J / h11) := by gcongr; exact_mod_cast (by omega : Q' ≤ h11)
      _ = J := by field_simp
  have h26 : Arithmetic2.logPlus ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / h11 := by
    rw [sq]; linarith
  have h8 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / h11) := mul_le_mul_of_nonneg_left h26 (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add h17 h24
    _ ≤ mulDefMulDef k * J := by unfold mulDefMulDef; push_cast; nlinarith

theorem absInl_mul_log_le (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {h11 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (tendstoAtTop : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ h11) (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k h11 J z ρ u g τ γ) (hq : q.Prime)
    (h6 : (q : ℝ) ≤ 2 * (mulDefMulDef k * J) ^ 10) (l : UnitFinAbbrev ι φ s) :
    absInlEqGtDivMul n k q J τ z u l * Real.log q ≤ absInlEq19 n k τ u l * (mulDefMulDef k * J) ∧
      Q' * (Arithmetic2.logPlus (absInlEq9 n k q J z u l) - absInlEqGtDivMul n k q J τ z u l * Real.log q) ≤
        mulDefMulDef k * J := by
  have hk : 1 ≤ k := by omega
  have h18 := hq.one_lt
  obtain ⟨hL, hη, h16, h17, h19⟩ := zero_lt_log_and hk tendstoAtTop h18 h6
  have hr : (0 : ℝ) < mulAddOneMulPow n k := zero_lt_mulAdd hk
  have hI := divMul_mul_log_le (n := n) hk hL h19.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨mul_le_mul13 hI,
      mul_sub_le_mulDef hk h19.le (logPlus_le_divMul_mul hL h19.le hr (hz l).1)⟩
  · refine ⟨hI, mul_sub_le_mulDef hk h19.le ?_⟩
    simp only [absInlEq9, Arithmetic2.logPlus, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨s3, -, hpos, h15⟩ := (hu j j.2).1 f
    fin_cases a
    · exact log_toNat_mul_log hk h18 hpos h15 h16 h19.le
    · exact divMul_mul_supEq_mulDef hk h18 hι hL h19.le hr hI h17 hQ (fun l => (hz l).1) s3 hpos
    · exact log_toNat_add_one hk h18 hpos h15 hη h19.le _
    · exact divMul_add_one_mul hk h18 hpos h19.le hL hr hη

end ExplicitBounds2.NSMulDefLe

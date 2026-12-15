import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa7
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber21
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber15
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2


private theorem exp_add_exp_le_exp_add {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤ Real.exp (a +
    1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_sub_one_le_exp_sub_exp {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section NSEqAbsNorm
variable {F : Type} [Field F] [NumberField F]

private theorem logMax_le {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : NSFactPrimeField.logMaxOne x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

omit [NumberField F] in
private theorem mul_eq_mul2 (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

omit [NumberField F] in
private theorem sub_le_add (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem le_maxOne {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ maxOneISup B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

omit [NumberField F] in
private theorem det_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H :
    ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [NumberField F] in
private theorem adjugate_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞
    F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine det_le_factorial_mul_pow w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

omit [NumberField F] in
private theorem sumFin_eq_gt_le_mul_exp {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (sumFinMul B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold sumFinMul
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem le_exp_add_log_add_one_mul {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (h10 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, h6⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← h6]
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h8
  have hN : 0 < N := Fin.pos j
  have h9 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := h6 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have h11 : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, h6]
    exact det_le_factorial_mul_pow v M (h10 v)
  have hlh : NSFactPrimeField.logMaxOne M.det ≤ Real.log P := logMax_le (Real.log_nonneg hP1) h11
  have x2 := (fieldNumber34 d F hd M.det).2 hM w
  have h14 : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have h15 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log h14, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * NSFactPrimeField.logMaxOne M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have fn99 : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have h16 : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← mul_eq_mul2, fn99]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [mul_eq_mul2, h6]
          exact mul_le_mul (adjugate_le_factorial_mul_pow w M hH (h10 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← h6]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right h15 (apply_nonneg _ _)).trans h16
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log h9]
      ring

omit [NumberField F] in
private theorem pow_mul_eq_pow_mul (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

omit [NumberField F] in
private theorem sum_eq_sum7 {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ :
    F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end NSEqAbsNorm

set_option maxHeartbeats 1000000 in
theorem leImp_kappa25_2 (hC : FieldNumberFieldFinrank8) : LeImpField12 kappa25 := by
  intro N q d t u hN F _ _ hd B hB x2 y _hy c J hc1 x3 hL tendstoAtTop
  classical
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h8
  have h9 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h10 : (0 : ℝ) < N := by linarith
  have h11 : 1 ≤ maxOneISup B := le_max_left _ _
  have h14 : 0 < maxOneISup B := lt_of_lt_of_le one_pos h11
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h15 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have h16 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg h11
  have h17 : oneAddLog B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxOneISup B) := rfl
  have h18 : 1 ≤ oneAddLog B := by linarith
  have h19 : kappa3MulOne F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [kappa3MulOne, kappa3]
  have h20 : kappa3MulOne F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B := by
    rw [h19]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h22 : 0 ≤ kappa3MulOne F d := by rw [h19]; positivity
  obtain ⟨P, h6⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * maxOneISup B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := h6 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ h11)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have h24 : (N : ℝ) ≤ N * oneAddLog B := le_mul_of_one_le_right h10.le h18
  have h25 : (d : ℝ) ≤ d * oneAddLog B := le_mul_of_one_le_right (by linarith) h18
  have h26 : Real.log N ≤ N * oneAddLog B := by
    have := Real.log_le_sub_one_of_pos h10
    linarith
  have h27 : Real.log (maxOneISup B) ≤ oneAddLog B := by linarith
  have pd : Real.log d ≤ d * oneAddLog B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have h28 : Real.log P ≤ ((N : ℝ) ^ 2 + N) * oneAddLog B := by
    have h29 : P ≤ ((N : ℝ) * maxOneISup B) ^ N := by
      rw [h6, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (pow_nonneg
          h14.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (maxOneISup B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * maxOneISup B) ^ N) := Real.log_le_log hP0 h29
        _ = N * (Real.log N + Real.log (maxOneISup B)) := by
          rw [Real.log_pow, Real.log_mul h10.ne' h14.ne']
    have h2 : Real.log N + Real.log (maxOneISup B) ≤ N * oneAddLog B + oneAddLog B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (maxOneISup B)) := h1
      _ ≤ N * (N * oneAddLog B + oneAddLog B) := mul_le_mul_of_nonneg_left h2 h10.le
      _ = ((N : ℝ) ^ 2 + N) * oneAddLog B := by ring
  have h30 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have h33 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h34 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, h35⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have h36 : 0 ≤ Y := by rw [h35]; positivity
  have h37 : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * oneAddLog B := by
    have := mul_le_mul_of_nonneg_left h28 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [h35]
    linarith
  obtain ⟨Z, h38⟩ : ∃ Z : ℝ, Z = (kappa24 N d : ℝ) * oneAddLog B := ⟨_, rfl⟩
  have hsum : kappa3MulOne F d + Y + Real.log N + Real.log (maxOneISup B) + Real.log d + 2 ≤ Z := by
    have hW : (kappa24 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 + ((d : ℝ) +
        1) * N +
        2 * N + d + 3 := by simp [kappa24]
    rw [h38, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (kappa13 N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ kappa13 N q d t := by
      unfold kappa13
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have h39 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (kappa25 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (kappa24 N d : ℝ) := by
      simp [kappa25, he]
    rw [hc] at tendstoAtTop
    rw [h38]
    linarith
  have h40 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg h10.le (by linarith)) (by linarith)
  have h41 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have h42 : 0 ≤ (N : ℝ) * Z := mul_nonneg h10.le (by linarith)
  have h43 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have h44 : 2 * e * Z ≤ J := by linarith
  have h45 : Z ≤ J := by linarith
  have h46 : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have h47 : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have h48 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (kappa9 N q t : ℝ) with hl
  set s : ℝ := (kappa8 N q : ℝ) with hs
  set A : ℝ := (kappa11 N q d t : ℝ) with hA
  have h49 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, kappa11]
  have h50 : 0 ≤ l := Nat.cast_nonneg _
  have h51 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (kappa8 N q : ℝ) := by
      unfold kappa8; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (kappa6 N q), Nat.cast_nonneg (α := ℝ) (kappa7 N q)]
    linarith
  have hg : ∀ w, kappa9MulSum q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have h52 : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h53 : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => x3 w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h54 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have h55 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have h56 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) := mul_le_mul_of_nonneg_right hN2 (by
      linarith)
  have h57 : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 h50
  have h58 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left h51 h55
    linarith
  have h59 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg h55 h50
  have h60 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have h61 : 0 ≤ (N : ℝ) * s := mul_nonneg h10.le (by linarith)
  have hA1 : 1 ≤ A := by rw [h49]; linarith
  have h62 : ∀ w, 1 ≤ A - kappa9MulSum q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h52 w) h50
    rw [hg, h49]
    linarith
  have G2 : ∀ w, 1 ≤ A + kappa9MulSum q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (h53 w) h50
    rw [hg, h49]
    linarith
  have mulZeroPow : ∀ w v, kappa9MulSum q t (c w) - kappa9MulSum q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (h52 w) h50
    have h2 := mul_le_mul_of_nonneg_left (h53 v) h50
    rw [hg, hg, h49]
    linarith
  have h63 : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := x3 w i
    rw [h49]
    linarith
  have h64 : ∀ w, J ≤ (A - kappa9MulSum q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (h62 w)) h46
    linarith
  have h65 : ∀ w, J ≤ (A + kappa9MulSum q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) h46
    linarith
  have h66 : ∀ w v, (kappa9MulSum q t (c w) - kappa9MulSum q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (mulZeroPow w v) h46
  have h67 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J := fun w i => mul_le_mul_of_nonneg_right (h63 w
      i) h46
  have h68 : J ≤ A * J := le_mul_of_one_le_left h46 hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, x4⟩ := hC d F hd (fun w => Real.exp ((A - kappa9MulSum q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - kappa9MulSum q t (c v)) * J)| ≤
      Real.exp (kappa3MulOne F d) := fun v => x4 v
  have h69 : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (kappa3MulOne F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose x5 h69 using h69
  obtain ⟨ε, h70⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then x5 ρ else 0 :=
    ⟨_, rfl⟩
  have h71 : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [h70]; simp only [if_neg h]
  have h72 : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤ Real.exp (kappa3MulOne F
      d) := fun v => by
    have h := h69 (num v) v
    rw [if_pos rfl] at h
    rw [h70]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (kappa3MulOne F
      d) := fun ρ v h => by
    rw [h70]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := h69 ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have h73 : kappa3MulOne F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have h74 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (h72 v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (kappa3MulOne F d)).trans
      (exp_add_exp_le_exp_add (by linarith))
  have h75 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (h72 v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := kappa3MulOne F d) (by linarith)).trans (by linarith)
  have h76 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact h74 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have h77 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - kappa9MulSum q t (c v)) * J +
      1) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - kappa9MulSum q t (c v)) * J) + Real.exp (kappa3MulOne F d)).trans
      (exp_add_exp_le_exp_add (by linarith [h64 v]))
  have h78 : ∀ v : InfinitePlace F, Real.exp ((A - kappa9MulSum q t (c v)) * J - 1) ≤ v (θ :
      F) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := kappa3MulOne F d) (by linarith [h64 v])).trans (by linarith)
  have h79 : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ maxOneISup B :=
    fun v f i j => (le82 _ v).trans (le_maxOne B f i j)
  have h81 : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) = sumFinMul B f i (fun j => ((y b j : 𝓞 F)
      : F)) := by
    intro f i b
    simp only [sumFinMul, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := le_exp_add_log_add_one_mul hd v (B (x2 v)) (hB (x2 v)) h11 (fun v' => h79 v' (x2 v)) (y b)
      (R := J) (fun i => by
        rw [h81]
        have := mul_le_mul_of_nonneg_right (hc1 v i) h46
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← h6] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [h35]; linarith))
  have h82 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤ Real.exp (2 * A * J + 1 +
      Real.log d) := fun v => by
    rw [sum_eq_sum7]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ x6 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => h76 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add (2 *
            A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have h83 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) :
      F) := fun v => by
    rw [sum_eq_sum7, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have h84 : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤ Real.exp (kappa3MulOne F d + Real.log
        d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ x6 ∈ Finset.univ.erase (num v), Real.exp (kappa3MulOne F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (kappa3MulOne F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (kappa3MulOne F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := sub_le_add v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_sub_one_le_exp_sub_exp (a := 2 * A * J - 1) (b := kappa3MulOne F d + Real.log d) (by
        linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [h75 v]

  have h85 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ kappa13 N q d t * v (θ : F) := fun v => pow_mul_eq_pow_mul v _ _ _
  have h86 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) :
      F) := fun v => by
    rw [h85]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (h83 v)) _)
      ((Real.exp_pos _).trans_le (h78 v))
  refine ⟨num, ε, θ, ⟨num.injective, h71, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine logMax_le (mul_nonneg (by positivity) h46) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine logMax_le (mul_nonneg (by linarith) h46) fun v => (h76 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine logMax_le (mul_nonneg (by linarith) h46) fun v => (h77 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [h65 v])
  ·
    intro w i b
    refine logMax_le (mul_nonneg (by linarith [h63 w i]) h46) fun v => ?_
    rw [mul_eq_mul2, h81]
    by_cases fn94 : v = w
    · subst fn94
      calc v (ε (num v) : F) * v (sumFinMul B (x2 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (h74 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have h87 : num v ≠ num w := fun h => fn94 (num.injective h)
      calc v (ε (num w) : F) * v (sumFinMul B (x2 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (kappa3MulOne F d) * ((N : ℝ) * maxOneISup B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v h87)
              (sumFin_eq_gt_le_mul_exp B (x2 w) i v (y b) h14.le (fun j => h79 v _ i j) (fun j => hyv v b
                  j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (kappa3MulOne F d + Real.log N + Real.log (maxOneISup B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log h10, Real.exp_log h14]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h67 w i])
  ·
    intro w
    refine logMax_le (mul_nonneg (by linarith [h62 w]) h46) fun v => ?_
    rw [mul_eq_mul2]
    by_cases fn94 : v = w
    · subst fn94
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - kappa9MulSum q t (c v)) * J + 1) :=
            mul_le_mul (h74 v) (h77 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have h87 : num v ≠ num w := fun h => fn94 (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (kappa3MulOne F d) * Real.exp ((A - kappa9MulSum q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v h87) (h77 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [h66 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have h88 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have h89 : e * (1 + Real.log d) ≤ e * Z := mul_le_mul_of_nonneg_left (by linarith) (by
        linarith)
    refine logMax_le (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by
        linarith))
      h46) fun v => ?_
    rw [h85]
    have h90 : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (h77 v).trans (Real.exp_le_exp.mpr (by linarith [h65 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ kappa13 N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ kappa13 N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (h82 v) _) h90 (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := h86 v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have h91 : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - kappa9MulSum q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (h83 v)
      have h92 := (Real.exp_pos _).trans_le (h78 v)
      rw [h85, Real.log_mul (pow_pos hs0 _).ne' h92.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (h83 v)
      have h2 : (A - kappa9MulSum q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le h92).mpr (h78 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have h93 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - kappa9MulSum q t (c
        v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have h94 : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have h95 : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left h94 (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (h86 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - kappa9MulSum q t (c v))
           * J - 1)) := by
          rw [hsplit, h93]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h91 v) (Nat.cast_nonneg _)

theorem leImp_kappa25 : LeImpField12 kappa25 :=
  leImp_kappa25_2 fieldNumber35

end ExplicitBounds2.SubspaceTheorem2

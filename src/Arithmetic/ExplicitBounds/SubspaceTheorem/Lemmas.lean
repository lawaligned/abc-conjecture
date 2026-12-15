import Arithmetic.ExplicitBounds.SubspaceTheorem.InvFunDefInfinitePlace

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial NSSumMemAdd SubspaceTheorem2.NSSumMemAdd

theorem impLe10 : ImpLeImpImpLeImpImp := by
  intro x2 cN arg53 frobLimit eqPtPointOfDef x3 x4 x5 x6 N q d t u hN F _ _ hd B x7 T x8 x9 y hli c a
      J hc1 x10
    x11 x12 x13 x14 hinf hfin hvol tendstoAtTop x15 ξ hξ x16 x17
  have h6 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (one_le_maxOne B)
  have h8 : 1 ≤ oneAddLog B := by unfold oneAddLog; linarith
  have h9 : Real.log (maxOneISup B) ≤ oneAddLog B - 1 := by unfold oneAddLog; linarith
  have hY : x2 N q d t u + cN N q d t u + arg53 N q d t u + 1 ≤ addMulAddAddMulAdd x2 cN arg53 N q d t u := by
    unfold addMulAddAddMulAdd; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h10 : 4 ≤ addMulAddAddMulAdd x2 cN arg53 N q d t u := by
    unfold addMulAddAddMulAdd
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ addMulAddAddMulAdd x2 cN arg53 N q d t u → (k : ℝ) * oneAddLog B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) tendstoAtTop
  have h11 : 4 ≤ J := by
    have h14 : (4 : ℝ) ≤ addMulAddAddMulAdd x2 cN arg53 N q d t u := by exact_mod_cast h10
    nlinarith
  have h15 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := frobLimit N q d t u hN F hd B x7 x8 y hli c J hc1 x10 hinf
      (hcF _ (by omega))
  obtain ⟨eq62, y', A, M, hF⟩ :=
    eqPtPointOfDef N q d t u hN F hd B x7 T x9 y hli a J x11 x12 x13 x14 hfin hI.logMaxLeOneAddOne2
        (hcF _ (by omega)) x15
  obtain ⟨j₁, j₂, x18, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    x3 N q d t u hN F hd B y hli J hI.logMaxLeOneAddOne2 (hcF _ (by omega)) ξ hξ x16 x17
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h16 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h17 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos h16.le hneg.le
    linarith [hP.h_pos]
  have h18 : Arithmetic2.logPlus M ≤ J := hF.logPlusLe2.trans (hcF _ (by omega))
  have h19 : Arithmetic2.logPlus M₀ ≤ J := hP.logPlusLe.trans (hcF _ (by omega))
  have hsize := logMax_absInl_eq_invFun hN h6 h15 hI hF hP
  refine ⟨absInlEq2 (t := t) B (invFunDefInfinitePlace num x8) y ε θ eq62 y' A a' cc gg s₀ t₀,
      invFunDefInfinitePlace num x8, M, M₀, x18, j₁, j₂,
    memRangeInvFunZeroTheorem num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      fn222 := sub_mul_le_memRange num hc1 x10
      hb := h17
      le25 := hP.le25
      ne6 := hP.ne6
      field20 := ?_
      ne := ?_
      small := ?_ }
  · exact eval_absInl_eq_fieldKappa (t := t) B (invFunDefInfinitePlace num x8) y ε θ eq62 y' A a' cc gg s₀ t₀ M M₀ x18
        j₁ j₂ hF.powMulSumMul hF.sumMulProdMemErase
      hP.mulEqMul2 hP.mulAddMulEqMul hP.mulAddMulEq
  · intro x m
    refine logMax_le5 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (coeff_le_sumMem3 _ m).trans ((sumMem_fieldKappa_le_mul hN B
        (invFunDefInfinitePlace num x8) M M₀ x18 hP.le25 j₁ j₂ x).trans
      ((mul_factorialMul_le_exp (by omega) B M M₀).trans (Real.exp_le_exp.2
        (one_add_mul_add_field_add_one x2 cN arg53 (by omega) h8 h9 hF.logPlusLe2 hP.logPlusLe))))
  · exact absInl_le_addMul hN h6 (sub_mul_le_memRange num hc1 x10) h17 hP.h_le
  · have h20 : ∀ n : ℕ, n ≤ addMulAddAddMulAddAdd N q d t u → (n : ℝ) * J ≤ addMulAddAddMulAddAdd N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h15
    obtain ⟨hNB, -, x19, -, -, hwB, x20⟩ := le_addMul_and_le N q d t u
    have h22 : d * mulKappa11Mul N q d t ≤ addMulAddAddMulAddAdd N q d t u := by
      have := mul_addMul_pow_le N q d t u
      have h2 : d * mulKappa11Mul N q d t ≤ addMulAddAdd2 N q d t u * addMulAddAdd2 N q d t u := Nat.mul_le_mul x19 hwB
      have h3 : addMulAddAdd2 N q d t u * addMulAddAdd2 N q d t u ≤ addMulAddAdd2 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h24 : 2 * d * N ≤ addMulAddAddMulAddAdd N q d t u := by
      have := mul_addMul_pow_le N q d t u
      have h2 : d * N ≤ addMulAddAdd2 N q d t u * addMulAddAdd2 N q d t u := Nat.mul_le_mul x19 hNB
      have h3 : addMulAddAdd2 N q d t u * addMulAddAdd2 N q d t u ≤ addMulAddAdd2 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : absInlEq2 (t := t) B (invFunDefInfinitePlace num x8) y ε θ eq62 y' A a' cc gg s₀ t₀ (absZeroEq19 0) =
          (∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t := rfl
      rw [hz]
      have hφ : NSFactPrimeField.logMaxOne ((∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t) ≤
          (mulKappa11Mul N q d t : ℝ) * J :=
        hsize (FinSubOneFinSub.eq12)
      have h25 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.sumPowMulNe
      have hu0 : ∀ g, Algebra.norm ℤ (eq62 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.neZero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (eq62 g) : ℤ) : ℝ) ^ mulAddSubMulAdd N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) : ℝ)| +
          ∑ g, (mulAddSubMulAdd N q t : ℝ) * Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| ≤
          Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_logPlus _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h25)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, x4 N q d t u _ _ _ _ _ J hN h6 (by linarith) hvol hI.mulKappa11MulAdd hF.mul2 hsum⟩
      calc Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t))
          ≤ d * NSFactPrimeField.logMaxOne ((∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t) := (x6 d F hd _).1
        _ ≤ d * ((mulKappa11Mul N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * mulKappa11Mul N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h20 _ h22
    | succ j =>
      have hz : absInlEq2 (t := t) B (invFunDefInfinitePlace num x8) y ε θ eq62 y' A a' cc gg s₀ t₀
          (absZeroEq19 (j + 1)) = cc := rfl
      rw [hz]
      have h26 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.neZero2
      refine ⟨?_, x5 N q d t u h' _ J hN h6 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_logPlus _)) (j + 1) (by omega) hj⟩
      have h27 : (1 : ℝ) ≤ d := by exact_mod_cast h6
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h15
      calc Arithmetic2.logPlus (Algebra.norm ℤ cc) ≤ d * NSFactPrimeField.logMaxOne cc := (x6 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.logMaxLeOneAddOne.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h20 _ h24
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.neZero7)
        hP.neZero5) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.sumPowMulNe
    · exact Algebra.norm_ne_zero_iff.2 hP.neZero6
    · exact Algebra.norm_ne_zero_iff.2 hP.neZero2
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (x7 f)
  · show Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ addMulAddAddMulAddAdd N q d t u * J
    have h1 := SubspaceTheorem2.NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := SubspaceTheorem2.NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := SubspaceTheorem2.NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := SubspaceTheorem2.NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := SubspaceTheorem2.NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ))
        (Algebra.norm ℤ gg)
    have x21 := SubspaceTheorem2.NSSumMemAdd.logPlus_prod_mem_le_sum_mem_logPlus Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have h28 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h27 : (1 : ℝ) ≤ d := by exact_mod_cast h6
    obtain ⟨-, -, t2⟩ := zero_le_one_div_mul_field_and N q d t
    have mulPowLe2 : Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * field25 N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.logMaxSumPowMul.trans ?_) h28)
      refine mul_le_mul_of_nonneg_right ?_ h15
      nlinarith
    have mulPow2 : Arithmetic2.logPlus (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.logMaxLeMul h28)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have cardFinPowLePow : Arithmetic2.logPlus (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.logMaxLeOneAddOne.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h15)) h28)
    have h29 : Real.log (maxOneISup B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have x22 : ∑ f, Arithmetic2.logPlus (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, Arithmetic2.logPlus (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((logMax_det_le_mul_add B f).trans (by
                have := mul_le_mul_of_nonneg_left h29 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) h28)
        _ = _ := by simp
    have x23 : (d : ℝ) * (2 * kappa11 N q d t * field25 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ addMulAddAddMulAddAdd N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (mul_kappa11_mul_field N q d t u)
      have e : ((d * (2 * kappa11 N q d t * field25 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * kappa11 N q d t * field25 N q d t + 1 + 2 * kappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have h30 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h33 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right x23 h15
    linarith only [h1, h2, h3, h4, h5, x21, mulPowLe2, mulPow2, cardFinPowLePow, x22, h18, h19, e1, e2]

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq

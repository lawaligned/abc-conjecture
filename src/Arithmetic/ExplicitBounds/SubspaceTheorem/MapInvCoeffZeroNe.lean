import Arithmetic.ExplicitBounds.SubspaceTheorem.InclOfMulAddAddOne

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2 NSAevalZeroOne

theorem mul_le_and_mul2 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * mulMulMulAdd N q d t ≤ addMulAddAddMulAddAdd N q d t u ∧
    d * (mulMulAddAdd N q d t + mulMulMulAdd N q d t) ≤ addMulAddAddMulAddAdd N q d t u ∧
    d * (mulMulAddAdd N q d t + mulKappa9Add N q d t + mulMulMulAdd N q d t) + d * mulAddOneMulAdd N (mulAddPowMul N q t) (mulKappa9Add N q d t) +
      d * addMulMulAddDef N q d t ≤ divDefEq N q d t u ∧
    d * ((N + 1) * addMulMulAddDef N q d t) + d * (mulMulAddAdd N q d t + addMulMulAddDef N q d t) ≤ divDefEq N q d t u ∧
    addMulMulAddDef N q d t ≤ addMulAddAddMulAddAdd N q d t u ∧ mulAddOne8 N q t ≤ addMulAddAddMulAddAdd N q d t u ∧ 1 ≤ addMulAddAddMulAddAdd N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + mulAddPowMul N q t + mulAddOne8 N q t + kappa11 N q d t + mulMulAddAdd N q d t + field25
      N q d t + kappa9MulMulAdd N q t +
    mulKappa9Add N q d t + addMulMulAddDef N q d t + mulAddOneMulKappa11 N q d t u + absZeroEq12 N q d t u (d + 1) + mulAbsZeroSub N q d t u (d + 1) +
    mulKappa11Mul N q d t + mulDefMulMul N q t + 10 := ⟨_, rfl⟩
  have hk : addMulAddAddMulAddAdd N q d t u = S ^ 8 := by rw [hS]; rfl
  have h6 : divDefEq N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h8 : 10 ≤ S := by omega
  have h9 : N ≤ S := by omega
  have h10 : d ≤ S := by omega
  have hTS : mulMulAddAdd N q d t ≤ S := by omega
  have h11 : mulKappa9Add N q d t ≤ S := by omega
  have h14 : addMulMulAddDef N q d t ≤ S := by omega
  have h15 : mulAddPowMul N q t ≤ S := by omega
  have hrS : mulAddOne8 N q t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have h16 : mulMulAddAdd N q d t * (field25 N q d t + 1) ≤ mulAddOneMulKappa11 N q d t u := by
    unfold mulAddOneMulKappa11
    have h1 : mulMulAddAdd N q d t * (field25 N q d t + 1) ≤
        2 * mulMulAddAdd N q d t * (2 * kappa11 N q d t * field25 N q d t + 2 * kappa11 N q d t) + mulMulAddAdd N q d t +
          2 * addMulMulAddDef N q d t * N := by
      have h17 : field25 N q d t ≤ 2 * kappa11 N q d t * field25 N q d t + 2 * kappa11 N q d t := by
        have : field25 N q d t ≤ kappa11 N q d t * field25 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : mulMulAddAdd N q d t * (field25 N q d t + 1) ≤
          mulMulAddAdd N q d t * (2 * kappa11 N q d t * field25 N q d t + 2 * kappa11 N q d t) + mulMulAddAdd N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h17) _
      have h18 : mulMulAddAdd N q d t * (2 * kappa11 N q d t * field25 N q d t + 2 * kappa11 N q d t) ≤
          2 * mulMulAddAdd N q d t * (2 * kappa11 N q d t * field25 N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : mulMulAddAdd N q d t * (field25 N q d t + 1) + mulKappa9Add N q d t + kappa9MulMulAdd N q t + mulDefMulMul N q t + 4 ≤
      S := by omega
  have h19 : mulMulMulAdd N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have h20 : mulAddOneMulAdd N (mulAddPowMul N q t) (mulKappa9Add N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : addMulAddPowMul (mulAddPowMul N q t) (mulKappa9Add N q d t) = addMulMulAddDef N q d t := rfl
    unfold mulAddOneMulAdd
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h9) (by omega)) (by omega)
  have h22 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h8
  have h24 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h8
  have h25 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h8
  have h26 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h8 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have h27 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * mulMulMulAdd N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h10 h19
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (mulMulAddAdd N q d t + mulMulMulAdd N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h10 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h6, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (mulMulAddAdd N q d t + mulKappa9Add N q d t + mulMulMulAdd N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h10 (by omega)
    have h2 : d * mulAddOneMulAdd N (mulAddPowMul N q t) (mulKappa9Add N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul h10 h20
    have h3 : d * addMulMulAddDef N q d t ≤ S * S := Nat.mul_le_mul h10 h14
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h6, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * addMulMulAddDef N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h10 (Nat.mul_le_mul (by omega) h14)
    have h2 : d * (mulMulAddAdd N q d t + addMulMulAddDef N q d t) ≤ S * (S + S) := Nat.mul_le_mul h10 (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact h14.trans h27
  · rw [hk]; exact hrS.trans h27
  · rw [hk]; exact (by omega : 1 ≤ S).trans h27

section Sec22
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem inclOf_eq {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : inclOf p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem map_rename_finSub_eq {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : FinSubOneFinSub N q d => (l, i)) (subOnePow3 (N := N) (q := q) (d := d) R j)) =
      subOnePow2 K (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j := by
  rw [subOnePow3, subOnePow2, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem inclOf_finSub_fin_eq_gt5 (f3 : FactPrimeCommRingFinImp) (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ addMulAddAddMulAddAdd N q d t u) :
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (C (M₀ : ModP.Fbar p) * subOnePow2 (ModP.Fbar p)
                (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁ -
            X (FinSubOneFinSub.g, i) * X (FinSubOneFinSub.a, i)) ∈ relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
              (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) ∧
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (C (M₀ : ModP.Fbar p) * (subOnePow2 (ModP.Fbar p)
                (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂ +
            C (n2 : ModP.Fbar p) * subOnePow2 (ModP.Fbar p)
                (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) - X (FinSubOneFinSub.g, i) * X
                    (FinSubOneFinSub.fn145, i)) ∈ relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
              (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
  have key := fun x => f3 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [fieldKappaMulMulAdd, absInlEq29, map_rename_finSub_eq]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [fieldKappaMulMulAdd, absInlEq29, map_rename_finSub_eq]

end Sec22

section Sec63
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem inclOf_finSub_fin_eq_gt6 (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (C (M₀ : (ModP.Fbar p)) * subOnePow2 (ModP.Fbar p)
            (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁ - X (FinSubOneFinSub.g, i) * X (FinSubOneFinSub.a, i)) ∈ relSpan p
                (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)))
    (h6 : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (C (M₀ : (ModP.Fbar p)) * (subOnePow2 (ModP.Fbar p)
            (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂ + C (n2 : (ModP.Fbar p)) * subOnePow2
                (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) -
        X (FinSubOneFinSub.g, i) * X (FinSubOneFinSub.fn145, i)) ∈ relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)))
    (h : MvPolynomial (Fin 2) (ModP.Fbar p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ δ *
            aeval ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)),
                inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn145, i))]
                        (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) h) -
      C (M₀ : (ModP.Fbar p)) ^ δ * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (aeval ![subOnePow2 (ModP.Fbar p)
              (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
                  subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] h) ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) * wtLE p
          (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, inclOf_eq] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, inclOf_eq, inclOf_eq] at h6
  have mulSubEq : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
          subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] h) =
      aeval ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁),
              inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                      (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        ((![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
            subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (ModP.Fbar p)) j)) =
        ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁),
                inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                        (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_aevalZero_eq_aeval_zero_one_sub, mulSubEq, ← aeval_eq_gt_mul_eq_pow_mul hh, ← aeval_eq_gt_mul_eq_pow_mul hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X l) ∈ wtLE p
      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 1 :=
          fun l => inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := (ModP.Fbar p)) (mulAddPowMul N q t) l
  refine mem_mul_wtLE_dep4 _ (aeval_sub_aeval_mem_mul_wtLE_dep (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_wtLE_dep2 _ le_rfl ?_
      show inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) * inclOf p
          (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)) -
        C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
            (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) ∈ _
      have e : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.g, i)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (X (FinSubOneFinSub.a, i)) -
          C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
              (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                  (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) =
          -(C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
              (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                  (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) - inclOf p
                  (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                      (X (FinSubOneFinSub.g, i)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                          (ModP.Fbar p) (X (FinSubOneFinSub.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_wtLE_dep2 _ le_rfl ?_
      show inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.g, i)) * (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (X (FinSubOneFinSub.fn145, i)) -
          algebraMap (ModP.Fbar p) _ (n2 : (ModP.Fbar p)) * inclOf p
              (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i))) -
        C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
            (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂) ∈ _
      have e : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.g, i)) * (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (X (FinSubOneFinSub.fn145, i)) -
          algebraMap (ModP.Fbar p) _ (n2 : (ModP.Fbar p)) * inclOf p
              (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i))) -
          C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
              (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                  (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂) =
          -(C (M₀ : (ModP.Fbar p)) * (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
              (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                  (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂) + C
                  (n2 : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                           (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                               (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁)) -
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                    (X (FinSubOneFinSub.g, i)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                        (X (FinSubOneFinSub.fn145, i))) +
          (n2 : (ModP.Fbar p)) • (C (M₀ : (ModP.Fbar p)) * inclOf p
                   (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                       (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) -
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                    (X (FinSubOneFinSub.g, i)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                        (X (FinSubOneFinSub.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem h6) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) * inclOf p
          (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)) ∈ _
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (hX1 _) (hX1 _)) (by linarith)
    · show inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.g, i)) * (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (X (FinSubOneFinSub.fn145, i)) -
          algebraMap (ModP.Fbar p) _ (n2 : (ModP.Fbar p)) * inclOf p
              (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) ∈ _
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (alg_dep_mem_wtLE_dep le_rfl _) (inclOf_eq_gt_add_one_subOne_mem (mulAddPowMul N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂) ∈ _
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (alg_dep_mem_wtLE_dep le_rfl _) (inclOf_eq_gt_add_one_subOne_mem (mulAddPowMul N q t) N _ j₂))
          (by linarith)

end Sec63

theorem mem_wtGE {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtGE p dep K ω x) (h : y ≤ x) : Q ∈ wtGE p dep K ω y :=
  mem_wtGE_dep_iff.2 fun a ha => h.trans (mem_wtGE_dep_iff.1 hQ a ha)

theorem mapInv_coeff_zero_ne {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (mapInvDefFactPrime p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [mapInvDefFactPrime, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (ModP.Fbar p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem inclOf_aeval_eq_aeval_eq_gt_inclOf {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    inclOf p dep K (aeval f h) = aeval (fun j => inclOf p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem inclOf_mul_inclOf_eq_gt_aevalZero_fbar {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (f3 : FactPrimeCommRingFinImp)
    (h6 : 1 ≤ addMulAddAddMulAddAdd N q d t u) (h : Fin d → MvPolynomial (Fin 2) (ModP.Fbar p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ addMulMulAddDef N q d t) {δ₁ : ℝ}
    (x2 : ∏ i, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
            (ModP.Fbar p) (aeval ![subOnePow2 (ModP.Fbar p)
                (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
                    subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] (h i)) ∈
      (nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 ⊔ relSpan p (ModP.Fbar p)
              (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p
          (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 δ₁) :
    inclOfFbarProd p N q d t * inclOfFbarProdFinAeval p N q d t (fun i => aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) ∈
      (nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 ⊔ relSpan p (ModP.Fbar p)
              (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p
          (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
        (max (δ₁ + d * addMulMulAddDef N q d t) (0 + d * ((N + 1) * addMulMulAddDef N q d t) +
            d * (mulMulAddAdd N q d t + addMulMulAddDef N q d t))) := by
  classical
  have x3 := fun i => inclOf_finSub_fin_eq_gt5 f3 σ B arg47 M M₀ n2 j₁ j₂ i h6
  have hX1 : ∀ l, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X l) ∈ wtLE p
      (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1 1 :=
          fun l => inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := (ModP.Fbar p)) (mulAddPowMul N q t) l
  have h8 : (0 : ℝ) ≤ addMulMulAddDef N q d t := Nat.cast_nonneg _
  have h9 : (0 : ℝ) ≤ mulMulAddAdd N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h10 : ∀ i, (δ i : ℝ) ≤ addMulMulAddDef N q d t := fun i => by exact_mod_cast hle i
  have fn17 : inclOfFbarProd p N q d t = ∏ i, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ addMulMulAddDef N q d t := by
    simp only [inclOfFbarProd, map_prod, map_mul, map_pow]
  have h11 : inclOfFbarProdFinAeval p N q d t (fun i => aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) =
      ∏ i, aeval (fun j => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          ((![X (FinSubOneFinSub.a, i), X (FinSubOneFinSub.fn145, i)] : Fin 2 → MvPolynomial _ (ModP.Fbar p)) j))
        (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) := by
    simp only [inclOfFbarProdFinAeval, map_prod, inclOf_aeval_eq_aeval_eq_gt_inclOf]
  have eA : ∀ i, (fun j => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      ((![X (FinSubOneFinSub.a, i), X (FinSubOneFinSub.fn145, i)] : Fin 2 → MvPolynomial _ (ModP.Fbar p)) j)) =
      ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)),
          inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn145, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at h11
  rw [fn17, h11, ← Finset.prod_mul_distrib]
  have eT : ∀ i, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
      (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ addMulMulAddDef N q d t *
      aeval ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)),
          inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn145, i))]
                  (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) =
      (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
              (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ (addMulMulAddDef N q d t - δ i)) *
      (inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ δ i *
        aeval ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)),
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn145, i))]
                    (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i))) := by
    intro i
    have e : inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
        (X (FinSubOneFinSub.g, i)) ^ addMulMulAddDef N q d t =
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                (X (FinSubOneFinSub.g, i)) ^ (addMulMulAddDef N q d t - δ i) * inclOf p
                (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
      fun i => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.g, i)) ^ δ i *
    aeval ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)),
        inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn145, i))]
                (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) with hα
  set β : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
      fun i => C (M₀ : (ModP.Fbar p)) ^ δ i *
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
                subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] (h i)) with hβ
  set x4 : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
      fun i => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
          (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t *
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.g, i)) ^ (addMulMulAddDef N q d t - δ i) with hP1
  have h14 : ∀ i, α i ∈ wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
      (((N : ℝ) + 1) * addMulMulAddDef N q d t) := by
    intro i
    have h1 := aeval_mem_wtLE_dep_mul (p := p) (ω := 1)
        ![inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.a, i)),
            inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) (X (FinSubOneFinSub.fn145, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i))
      (aevalZero_isHomogeneous _ (hhom i)).totalDegree_le
    refine mem_wtLE_dep7 (mul_mem_wtLE_dep_add (inclOf_eq_gt_add_one_pow_mem (mulAddPowMul N q t) _ (δ i)) h1) ?_
    nlinarith [h10 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h15 : ∀ i, β i ∈ wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
      (((N : ℝ) + 1) * addMulMulAddDef N q d t) := by
    intro i
    have h1 := aeval_mem_wtLE_dep_mul (p := p) (ω := 1)
        (fun j => inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            ((![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
                subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (ModP.Fbar p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁) ∈ _
          exact inclOf_eq_gt_add_one_subOne_mem (p := p) (K := (ModP.Fbar p)) (mulAddPowMul N q t) N _ j₁
        · show inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
              (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂) ∈ _
          exact inclOf_eq_gt_add_one_subOne_mem (p := p) (K := (ModP.Fbar p)) (mulAddPowMul N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← inclOf_aeval_eq_aeval_eq_gt_inclOf] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_wtLE_dep7 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (alg_dep_mem_wtLE_dep le_rfl (M₀ : (ModP.Fbar p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ addMulMulAddDef N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h10 i) hN1 (Nat.cast_nonneg _) h8
    nlinarith
  have hdiff := prod_mem_sub_prod_mem_mul_wtLE (relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
      (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (addMulMulAddDef N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h8)
    (fun i _ => mem_mul_wtLE_dep4 _ (inclOf_finSub_fin_eq_gt6 hN σ B arg47 M M₀ n2 j₁ j₂ i (x3 i).1 (x3 i).2
        (h i) (hhom i))
      (by nlinarith [h10 i]))
    (fun i _ => h14 i) (fun i _ => h15 i)
  have x5 : ∏ i, x4 i ∈ wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
      (∑ _i : Fin d, ((mulMulAddAdd N q d t : ℝ) + addMulMulAddDef N q d t)) :=
    prod_mem_wtLE_dep_sum_mem _ _ _ fun i _ => mem_wtLE_dep7 (mul_mem_wtLE_dep_add (inclOf_eq_gt_add_one_pow_mem (mulAddPowMul N q t) _ _)
      (inclOf_eq_gt_add_one_pow_mem (mulAddPowMul N q t) _ _)) (by
        have : ((addMulMulAddDef N q d t - δ i : ℕ) : ℝ) ≤ addMulMulAddDef N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have h16 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h16] at x5
  rw [h16] at hdiff
  have e2 : (∏ i, x4 i) * ∏ i, α i = (∏ i, x4 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (ModP.Fbar p)) ^ δ i * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
          (ModP.Fbar p) (X (FinSubOneFinSub.g, i)) ^ (addMulMulAddDef N q d t - δ i))) *
        ∏ i, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t *
          inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
                  (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
                      subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂] (h i)) := by
    have : (∏ i, x4 i) * ∏ i, β i = (∏ i, (C (M₀ : (ModP.Fbar p)) ^ δ i * inclOf p
        (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.g, i)) ^ (addMulMulAddDef N q d t - δ i))) *
        ∏ i, inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t * inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1)
                (ModP.Fbar p) (aeval ![subOnePow2 (ModP.Fbar p)
                    (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₁,
                        subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOneFinSub.y b j' : FinSubOneFinSub N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_mul2 le_sup_right (wtLE2 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_mul_wtLE_dep_add3 _ x5 hdiff)
  · have hQ : ∏ i, (C (M₀ : (ModP.Fbar p)) ^ δ i * inclOf p
        (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.g, i)) ^ (addMulMulAddDef N q d t - δ i)) ∈
        wtLE p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p) 1
                (∑ _i : Fin d, (addMulMulAddDef N q d t : ℝ)) :=
      prod_mem_wtLE_dep_sum_mem _ _ _ fun i _ => mem_wtLE_dep7
          (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (alg_dep_mem_wtLE_dep le_rfl (M₀ : (ModP.Fbar p))) (δ i))
        (inclOf_eq_gt_add_one_pow_mem (mulAddPowMul N q t) _ _)) (by
          have : ((addMulMulAddDef N q d t - δ i : ℕ) : ℝ) ≤ addMulMulAddDef N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [h16] at hQ
    exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add3 _ hQ x2) (le_max_left _ _)

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq

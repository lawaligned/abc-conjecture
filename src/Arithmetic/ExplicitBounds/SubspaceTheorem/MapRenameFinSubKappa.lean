import Arithmetic.ExplicitBounds.SubspaceTheorem.InclOfKappa10AddOne
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2 NSAevalZeroOne

theorem mul_le_and_mul2 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * kappa12MulKappa13 N q d t ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa12MulKappa13 N q d t) ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa14 N q d t + kappa12MulKappa13 N q d t) + d * mulAddOneMulAdd N (kappa10 N q t) (kappa14 N q d
        t) +
      d * kappa16 N q d t ≤ kappa22DivDef N q d t u ∧
    d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) ≤ kappa22DivDef N q d t u ∧
    kappa16 N q d t ≤ kappa22 N q d t u ∧ kappa5 N t ≤ kappa22 N q d t u ∧ 1 ≤ kappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t +
      kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10 := ⟨_, rfl⟩
  have hk : kappa22 N q d t u = S ^ 8 := by rw [hS]; rfl
  have h6 : kappa22DivDef N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h8 : 10 ≤ S := by omega
  have h9 : N ≤ S := by omega
  have h10 : d ≤ S := by omega
  have hTS : kappa12 N q d t ≤ S := by omega
  have h11 : kappa14 N q d t ≤ S := by omega
  have h14 : kappa16 N q d t ≤ S := by omega
  have h15 : kappa10 N q t ≤ S := by omega
  have hrS : kappa5 N t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have h16 : kappa12 N q d t * (kappa13 N q d t + 1) ≤ kappa17 N q d t u := by
    unfold kappa17
    have h1 : kappa12 N q d t * (kappa13 N q d t + 1) ≤
        2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
          2 * kappa16 N q d t * N := by
      have h17 : kappa13 N q d t ≤ 2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t := by
        have : kappa13 N q d t ≤ kappa11 N q d t * kappa13 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : kappa12 N q d t * (kappa13 N q d t + 1) ≤
          kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h17) _
      have h18 : kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) ≤
          2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4 ≤ S
      := by omega
  have h19 : kappa12MulKappa13 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have h20 : mulAddOneMulAdd N (kappa10 N q t) (kappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : addMulAddPowMul (kappa10 N q t) (kappa14 N q d t) = kappa16 N q d t := rfl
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
    calc d * kappa12MulKappa13 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h10 h19
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (kappa12 N q d t + kappa12MulKappa13 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h10 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h6, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (kappa12 N q d t + kappa14 N q d t + kappa12MulKappa13 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h10 (by omega)
    have h2 : d * mulAddOneMulAdd N (kappa10 N q t) (kappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul h10 h20
    have h3 : d * kappa16 N q d t ≤ S * S := Nat.mul_le_mul h10 h14
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h22, h24, h25, h26, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [h6, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * kappa16 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h10 (Nat.mul_le_mul (by omega) h14)
    have h2 : d * (kappa12 N q d t + kappa16 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h10 (by omega)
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

omit [Fact p.Prime] in
private theorem inclOf_eq {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : inclOf p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem map_rename_finSub_kappa5 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : FinSubOne3 N q d (kappa5 N t) => (l, i)) (subOnePow4 (N := N) (q := q) (d := d) (r₁
        := kappa5 N t) R j)) =
      subOnePow2 K (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j := by
  rw [subOnePow4, subOnePow2, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem inclOf_finSub_fin_eq_gt5 (f3 : FactPrimeCommRing3) (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ kappa22 N q d t u) :
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (C (M₀ :
            ModP.Fbar p) * subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N
                t)), i)) j₁ -
            X (FinSubOne3.g, i) * X (FinSubOne3.a, i)) ∈ relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) ∧
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (C (M₀ :
            ModP.Fbar p) * (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N
                t)), i)) j₂ +
            C (n2 : ModP.Fbar p) * subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                (kappa5 N t)), i)) j₁) - X (FinSubOne3.g, i) * X (FinSubOne3.fn145, i)) ∈ relSpan p (ModP.Fbar p) (kappa10
                    N q t + 1) (kappa22 N q d t u)
              (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) := by
  have key := fun x => f3 N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [absInlKappa13KappaMul, absInlEq28, map_rename_finSub_kappa5]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [absInlKappa13KappaMul, absInlEq28, map_rename_finSub_kappa5]

end Sec22

section Sec63
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem inclOf_finSub_fin_eq_gt6 (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (C (M₀
        : (ModP.Fbar p)) * subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N
            t)), i)) j₁ - X (FinSubOne3.g, i) * X (FinSubOne3.a, i)) ∈ relSpan p (ModP.Fbar p) (kappa10 N q t +
                1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)))
    (h6 : inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (C (M₀
        : (ModP.Fbar p)) * (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5
            N t)), i)) j₂ + C (n2 : (ModP.Fbar p)) * subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y
                b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁) -
        X (FinSubOne3.g, i) * X (FinSubOne3.fn145, i)) ∈ relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (ModP.Fbar p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g,
            i)) ^ δ *
            aeval ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
                (FinSubOne3.a, i)), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                    1) (ModP.Fbar p) (X (FinSubOne3.fn145, i))] (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) h) -
      C (M₀ : (ModP.Fbar p)) ^ δ * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
          1) (ModP.Fbar p) (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q
              d (kappa5 N t)), i)) j₁, subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                  (kappa5 N t)), i)) j₂] h) ∈
      relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) * wtLE p (fun _ : FinSubOne3 N q d
              (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, inclOf_eq] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, inclOf_eq, inclOf_eq] at h6
  have mulSubEq : inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (aeval
      ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁, subOnePow2
          (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₂] h) =
      aeval ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (subOnePow2
          (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)),
              i)) j₁), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                  1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q
                      d (kappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (ModP.Fbar p) ((![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N
            t)), i)) j₁, subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (ModP.Fbar p)) j)) =
        ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (subOnePow2
            (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)),
                i)) j₁), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                    1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N
                        q d (kappa5 N t)), i)) j₂)] := by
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
  have hX1 : ∀ l, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
      p) (X l) ∈ wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
          p) 1 1 :=
              fun l => NSAevalZeroOne.inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := (ModP.Fbar p)) (kappa10 N q t) l
  refine mem_mul_wtLE_dep4 _ (aeval_sub_aeval_mem_mul_wtLE_dep (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_wtLE_dep2 _ le_rfl ?_
      show inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.g, i)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ModP.Fbar p) (X (FinSubOne3.a, i)) -
        C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                (kappa5 N t)), i)) j₁) ∈ _
      have e : inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.g, i)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ModP.Fbar p) (X (FinSubOne3.a, i)) -
          C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                  (kappa5 N t)), i)) j₁) =
          -(C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                  (kappa5 N t)), i)) j₁) - inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t
                      + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t)
                          × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_wtLE_dep2 _ le_rfl ?_
      show inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.g, i)) * (inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
              (ModP.Fbar p) (X (FinSubOne3.fn145, i)) -
          algebraMap (ModP.Fbar p) _ (n2 : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.a, i))) -
        C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                (kappa5 N t)), i)) j₂) ∈ _
      have e : inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.g, i)) * (inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
              (ModP.Fbar p) (X (FinSubOne3.fn145, i)) -
          algebraMap (ModP.Fbar p) _ (n2 : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.a, i))) -
          C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                  (kappa5 N t)), i)) j₂) =
          -(C (M₀ : (ModP.Fbar p)) * (inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d
                  (kappa5 N t)), i)) j₂) + C (n2 : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d
                      (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p)
                          (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁)) -
            inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
                    (FinSubOne3.g, i)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                        1) (ModP.Fbar p) (X (FinSubOne3.fn145, i))) +
          (n2 : (ModP.Fbar p)) • (C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N
                   t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' =>
                       ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁) -
            inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
                    (FinSubOne3.g, i)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                        1) (ModP.Fbar p) (X (FinSubOne3.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem h6) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.g, i)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (ModP.Fbar p) (X (FinSubOne3.a, i)) ∈ _
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (hX1 _) (hX1 _)) (by linarith)
    · show inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.g, i)) * (inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
            (ModP.Fbar p) (X (FinSubOne3.fn145, i)) -
          algebraMap (ModP.Fbar p) _ (n2 : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N
            t)), i)) j₁) ∈ _
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (alg_dep_mem_wtLE_dep le_rfl _) (inclOf_eq_gt_add_one_subOne_mem (kappa10 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (ModP.Fbar p)) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) (ModP.Fbar p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N
            t)), i)) j₂) ∈ _
      exact mem_wtLE_dep7 (mul_mem_wtLE_dep_add (alg_dep_mem_wtLE_dep le_rfl _) (inclOf_eq_gt_add_one_subOne_mem (kappa10 N q t) N _ j₂)) (by
          linarith)

end Sec63

end ExplicitBounds2.SubspaceTheorem2

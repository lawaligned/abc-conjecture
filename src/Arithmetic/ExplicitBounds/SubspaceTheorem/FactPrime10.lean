import Arithmetic.ExplicitBounds.SubspaceTheorem.MapRenameFinSubKappa

section
noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2 NSAevalZeroOne

private theorem mem_wtGE {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω
    : ι → ℝ}
    {x y : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtGE p dep K ω x) (h : y ≤ x) : Q ∈ wtGE p dep K ω y :=
  mem_wtGE_dep_iff.2 fun a ha => h.trans (mem_wtGE_dep_iff.1 hQ a ha)

private theorem mem_restrictSupport2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : Alg K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ restrictSupportAbsLeZeroSucc_pos p K m N x) (h : y ≤
        x) : Q ∈ restrictSupportAbsLeZeroSucc_pos p K m N y := by
  rw [restrictSupportAbsLeZeroSucc_pos, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem mapInv_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i
        : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (mapInvDef p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [mapInvDef, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (ModP.Fbar p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem inclOf_aeval_eq_aeval_eq_gt_inclOf {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    inclOf p dep K (aeval f h) = aeval (fun j => inclOf p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem inclOf_mul_inclOf_eq_gt_aevalZero_fbar {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN :
    2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47
        : Fin d → Fin q)
    (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (f3 : FactPrimeCommRing3)
    (h8 : 1 ≤ kappa22 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (ModP.Fbar p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ kappa16 N q d t) {δ₁ : ℝ}
    (x2 : ∏ i, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p)
        (X (FinSubOne3.fn235, i)) ^ kappa12 N q d t * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q
            t + 1) (ModP.Fbar p) (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' :
                FinSubOne3 N q d (kappa5 N t)), i)) j₁, subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' :
                    FinSubOne3 N q d (kappa5 N t)), i)) j₂] (h i)) ∈
      (nullEqFin2 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2
          j₁ j₂)
          (absInlEq15 N q d t c h') (absZeroEqGtMul N q d t u h') (absZeroEqGtKappa12 N q d t u) 1 ⊔ relSpan p (ModP.Fbar
              p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) * wtLE p (fun _ : FinSubOne3 N q d
              (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1 δ₁) :
    inclOfFbarProdFinPow p N q d t * inclOfFbarProd2 p N q d t (fun i => aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) ∈
      (nullEqFin2 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2
          j₁ j₂)
          (absInlEq15 N q d t c h') (absZeroEqGtMul N q d t u h') (absZeroEqGtKappa12 N q d t u) 1 ⊔ relSpan p (ModP.Fbar
              p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) * wtLE p (fun _ : FinSubOne3 N q d
              (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1
        (max (δ₁ + d * kappa16 N q d t) (0 + d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t +
            kappa16 N q d t))) := by
  classical
  have x3 := fun i => inclOf_finSub_fin_eq_gt5 f3 σ B arg47 M M₀ n2 j₁ j₂ i h8
  have hX1 : ∀ l, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
      p) (X l) ∈ wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
          p) 1 1 :=
              fun l => NSAevalZeroOne.inclOf_eq_gt_add_one_mem_wtLE3 (p := p) (K := (ModP.Fbar p)) (kappa10 N q t) l
  have h9 : (0 : ℝ) ≤ kappa16 N q d t := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h10 : ∀ i, (δ i : ℝ) ≤ kappa16 N q d t := fun i => by exact_mod_cast hle i
  have fn17 : inclOfFbarProdFinPow p N q d t = ∏ i, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
      1) (ModP.Fbar p) (X (FinSubOne3.fn235, i)) ^ kappa12 N q d t * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
          Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ kappa16 N q d t := by
    simp only [inclOfFbarProdFinPow, map_prod, map_mul, map_pow]
  have h11 : inclOfFbarProd2 p N q d t (fun i => aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) =
      ∏ i, aeval (fun j => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
          (ModP.Fbar p) ((![X (FinSubOne3.a, i), X (FinSubOne3.fn145, i)] : Fin 2 → MvPolynomial _
              (ModP.Fbar p)) j))
        (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) := by
    simp only [inclOfFbarProd2, map_prod, inclOf_aeval_eq_aeval_eq_gt_inclOf]
  have eA : ∀ i, (fun j => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (ModP.Fbar p) ((![X (FinSubOne3.a, i), X (FinSubOne3.fn145, i)] : Fin 2 → MvPolynomial _ (ModP.Fbar
          p)) j)) =
      ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.a, i)), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ModP.Fbar p) (X (FinSubOne3.fn145, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at h11
  rw [fn17, h11, ← Finset.prod_mul_distrib]
  have eT : ∀ i, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
      p) (X (FinSubOne3.fn235, i)) ^ kappa12 N q d t * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q
          t + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ kappa16 N q d t *
      aeval ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.a, i)), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ModP.Fbar p) (X (FinSubOne3.fn145, i))] (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) =
      (inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.fn235, i)) ^ kappa12 N q d t * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ (kappa16 N q d t - δ i)) *
      (inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g,
          i)) ^ δ i *
        aeval ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
            (FinSubOne3.a, i)), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
                1) (ModP.Fbar p) (X (FinSubOne3.fn145, i))] (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h
                    i))) := by
    intro i
    have e : inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.g, i)) ^ kappa16 N q d t =
        inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
                (FinSubOne3.g, i)) ^ (kappa16 N q d t - δ i) * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d =>
                    kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun
      i => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.g, i)) ^ δ i *
    aeval ![inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.a, i)), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
            p) (X (FinSubOne3.fn145, i))] (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i)) with hα
  set β : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun
      i => C (M₀ : (ModP.Fbar p)) ^ δ i *
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (aeval ![subOnePow2
            (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)),
                i)) j₁, subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)),
                    i)) j₂] (h i)) with hβ
  set x4 : Fin d → Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
      fun i => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
          (FinSubOne3.fn235, i)) ^ kappa12 N q d t *
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g,
            i)) ^ (kappa16 N q d t - δ i) with hP1
  have h14 : ∀ i, α i ∈ wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
      1) (ModP.Fbar p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := NSAevalZeroOne.aeval_mem_wtLE_dep_mul (p := p) (ω := 1) ![inclOf p
        (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d =>
        kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.a, i)), inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
                Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.fn145, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h
          i))
      (aevalZero_isHomogeneous _ (hhom i)).totalDegree_le
    refine mem_wtLE_dep7 (mul_mem_wtLE_dep_add (inclOf_eq_gt_add_one_pow_mem (kappa10 N q t) _ (δ i)) h1) ?_
    nlinarith [h10 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h15 : ∀ i, β i ∈ wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
      1) (ModP.Fbar p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := NSAevalZeroOne.aeval_mem_wtLE_dep_mul (p := p) (ω := 1)
        (fun j => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) ×
        Fin d => kappa10 N q t + 1) (ModP.Fbar p) ((![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b
            j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁, subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' :
                FinSubOne3 N q d (kappa5 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (ModP.Fbar p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
            p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i))
                j₁) ∈ _
          exact inclOf_eq_gt_add_one_subOne_mem (p := p) (K := (ModP.Fbar p)) (kappa10 N q t) N _ j₁
        · show inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar
            p) (subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i))
                j₂) ∈ _
          exact inclOf_eq_gt_add_one_subOne_mem (p := p) (K := (ModP.Fbar p)) (kappa10 N q t) N _ j₂) (h i) (hhom
              i).totalDegree_le
    rw [← inclOf_aeval_eq_aeval_eq_gt_inclOf] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_wtLE_dep7 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (alg_dep_mem_wtLE_dep le_rfl (M₀ : (ModP.Fbar p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ kappa16 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (h10 i) hN1 (Nat.cast_nonneg _) h9
    nlinarith
  have hdiff := prod_mem_sub_prod_mem_mul_wtLE (relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
      (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) +
          1) * (kappa16 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h9)
    (fun i _ => mem_mul_wtLE_dep4 _ (inclOf_finSub_fin_eq_gt6 hN σ B arg47 M M₀ n2 j₁ j₂ i (x3 i).1 (x3 i).2
        (h i) (hhom i))
      (by nlinarith [h10 i]))
    (fun i _ => h14 i) (fun i _ => h15 i)
  have x5 : ∏ i, x4 i ∈ wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t +
      1) (ModP.Fbar p) 1 (∑ _i : Fin d, ((kappa12 N q d t : ℝ) + kappa16 N q d t)) :=
    NSAevalZeroOne.prod_mem_wtLE_dep_sum_mem _ _ _
        fun i _ => mem_wtLE_dep7 (mul_mem_wtLE_dep_add (inclOf_eq_gt_add_one_pow_mem (kappa10 N q t) _ _)
      (inclOf_eq_gt_add_one_pow_mem (kappa10 N q t) _ _)) (by
        have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have h16 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h16] at x5
  rw [h16] at hdiff
  have e2 : (∏ i, x4 i) * ∏ i, α i = (∏ i, x4 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (ModP.Fbar p)) ^ δ i * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10
          N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
            (FinSubOne3.fn235, i)) ^ kappa12 N q d t *
          inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (aeval
                  ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁,
                      subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)),
                              i)) j₂] (h i)) := by
    have : (∏ i, x4 i) * ∏ i, β i = (∏ i, (C (M₀ : (ModP.Fbar p)) ^ δ i * inclOf p (fun _ : FinSubOne3 N
        q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ (kappa16 N q d t
            - δ i))) *
        ∏ i, inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
            (FinSubOne3.fn235, i)) ^ kappa12 N q d t * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q
                t + 1) (ModP.Fbar p) (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' :
                    FinSubOne3 N q d (kappa5 N t)), i)) j₁, subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b
                        j' : FinSubOne3 N q d (kappa5 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_mul2 le_sup_right (wtLE2 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_mul_wtLE_dep_add3 _ x5 hdiff)
  · have hQ : ∏ i, (C (M₀ : (ModP.Fbar p)) ^ δ i * inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d
      => kappa10 N q t + 1) (ModP.Fbar p) (X (FinSubOne3.g, i)) ^ (kappa16 N q d t - δ i)) ∈
        wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1 (∑ _i :
                Fin d, (kappa16 N q d t : ℝ)) :=
      NSAevalZeroOne.prod_mem_wtLE_dep_sum_mem _ _ _
          fun i _ => mem_wtLE_dep7 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (alg_dep_mem_wtLE_dep le_rfl (M₀ :
          (ModP.Fbar p))) (δ i))
        (inclOf_eq_gt_add_one_pow_mem (kappa10 N q t) _ _)) (by
          have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [h16] at hQ
    exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add3 _ hQ x2) (le_max_left _ _)

theorem factPrime143 : FactPrimeImpFactPrime3 := by
  intro x3 x4 h8 x5 f3 h9 hDiv
  intro N q d t u hN hd p _ hp R _ σ B arg47 M M₀ n2 j₁ j₂ x6 hj hM x7 x8 c h' hc hh'
  classical
  obtain ⟨n1, h10, zeroDefGe, h11, x9, x10, x11⟩ := mul_le_and_mul2 (N := N) (q := q) (d := d) (t := t) (u
      := u) hN hd
  have h6 : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ kappa10 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ kappa5 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ kappa5 N t := Nat.one_le_iff_ne_zero.2 (by unfold kappa5 kappa4; positivity)
  have h14 : (4 * kappa10 N q t + 4) * (kappa10 N q t + 1) * (kappa5 N t + 1) ≤ kappa12 N q d t := by
      unfold kappa12; omega
  have hTm : ((4 * kappa10 N q t + 4) * (kappa10 N q t + 1) * (kappa5 N t + 1) : ℝ) ≤ kappa12 N q d t := by
      exact_mod_cast h14
  have h15 : (4 * kappa10 N q t + 4 : ℝ) ≤ kappa12 N q d t := by
    have h1 : 4 * kappa10 N q t + 4 ≤ (4 * kappa10 N q t + 4) * ((kappa10 N q t + 1) * (kappa5 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h14
  have h16 : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ kappa12 N q d t := by
    have h1 : kappa10 N q t + 2 ≤ (4 * kappa10 N q t + 4) * (kappa5 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (kappa10 N q t), Nat.zero_le (kappa10 N q t * kappa5 N t)]
    have h2 : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ (4 * kappa10 N q t + 4) * (kappa10 N q t + 1) * (kappa5 N
        t + 1) :=
      calc _ ≤ (kappa10 N q t + 1) * ((4 * kappa10 N q t + 4) * (kappa5 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans h14
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) ≤ 2 ^ kappa7 N q := by
    have e : 2 ^ kappa7 N q = 2 ^ kappa6 N q * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) := by
      rw [kappa7, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ x12 x13 x14 x15 x16 using fun i : Fin d =>
    x3 p (ModP.Fbar p) N q (kappa5 N t) (kappa6 N q) (kappa7 N q) (kappa9 N q t) (kappa10 N q t) (kappa12 N q d
        t)
      (mapInvDef p N q d σ B i) (by omega) (lt_of_le_of_lt x10 hp) hb hc' rfl h16
  have hds : ∀ i, γ i ≤ kappa14 N q d t := by
    intro i
    have e : ((kappa14 N q d t : ℕ) : ℝ) = N * (kappa9 N q t + 3 + (kappa6 N q + 1 + 2 * kappa7 N
        q)) * kappa12 N q d t := by
      simp only [kappa14, kappa8]; push_cast; ring
    have := x14 i
    rw [e]; linarith
  have h17 : ∀ I : Mon fun _ : Fin N => kappa10 N q t + 1, 0 ≤ wdeg p 1 I :=
    fun I => zero_le36 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : Mon fun _ : Fin N => kappa10 N q t + 1), wdeg p 1 I ≤ 4 * (kappa10 N q t : ℝ) +
      3 → ∀ j,
      ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1) (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t)
          N (mapInvDef p N q d σ B i f))
          (D p (ModP.Fbar p) I (P0 i)) ∈ wtGE p (fun _ : Fin N => kappa10 N q t + 1) (ModP.Fbar
              p) (indWt {j}) (kappa9 N q t * kappa12 N q d t) := by
    intro i f I hI j
    exact mem_wtGE (h8 p (ModP.Fbar p) N _ _ (P0 i) _ _ (mapInv_coeff_zero_ne_zero σ B i f (x8 i f))
        (x15 i f) I hI j) (by linarith)
  have h18 : ∀ i f (I : Mon fun _ : Fin N => kappa10 N q t + 1), wdeg p 1 I ≤ 4 * (kappa10 N q t : ℝ) + 3
      →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ModP.Fbar p) _ (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N e)
          (ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i
              f)) (D p (ModP.Fbar p) I (P0 i))) ∈
        restrictSupportAbsLeZeroSucc_pos p (ModP.Fbar p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : wdeg p 1 I ≤ ((4 * kappa10 N q t + 3 : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := x4 p (ModP.Fbar p) N (kappa5 N t) (kappa10 N q t) (4 * kappa10 N q t + 3) (mapInvDef p N q
        d σ
        B i f) e (P0 i) _
      (mapInv_coeff_zero_ne_zero σ B i f (x8 i f)) hle (x16 i f e he hle) I hI'
    refine mem_restrictSupport2 h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have h19 : (kappa8 N q : ℝ) = kappa6 N q + 2 * kappa7 N q + 4 := by simp [kappa8]
    rw [show ((4 * kappa10 N q t + 3 : ℕ) : ℝ) = 4 * (kappa10 N q t : ℝ) + 3 by push_cast; ring, h19]
    nlinarith [mul_le_mul_of_nonneg_right hE h6, hTm]
  have h20 : ∀ i (I : Mon fun _ : Fin N => kappa10 N q t + 1) (a : Fin (N - 1) → WittVector p
      (ModP.Fbar p)),
      wdeg p 1 I ≤ 4 * (kappa10 N q t : ℝ) + 3 →
      (∃ R' : Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1, R' ∈ wtLE
          p _ _ 1 (kappa12MulKappa13 N q d t) ∧
        R' ∈ wtLE p _ _ (fun x => absInlEq15 N q d t c h' x.1) (absZeroEqGtMul N q d t u h' 0 / d) ∧
        inclOfFbarPowKappa12Mul p N q d t (kappa10 N q t + 1) i a (D p (ModP.Fbar p) I (P0
                i)) - R' ∈ relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) * wtLE p _ _ 1 (kappa12MulKappa13 N q d t)) ∧
      inclOfFbarPowKappa12Mul p N q d t (kappa10 N q t + 1) i a (D p (ModP.Fbar p) I (P0 i)) ∈
        (Submodule.span (ModP.Fbar p) {inclOf p _ (ModP.Fbar p) (X (FinSubOne3.eq12, i)) ^ kappa12 N q d
            t} ⊔ relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) * wtLE p _ _ 1 (kappa12MulKappa13 N q d t) ∧
      inclOfFbarPowKappa12Mul p N q d t (kappa10 N q t + 1) i a (D p (ModP.Fbar p) I (P0 i)) ∈
        wtLE p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1 (kappa12 N q
                d t + (kappa14 N q d t : ℝ)) := by
    intro i I a hI
    have x17 := mem_wtEq_dep_sub I (x13 i)
    have hγ' : γ i - wdeg p 1 I ≤ kappa14 N q d t := by linarith [hds i, h17 I]
    exact ⟨h9 N q d t u hN hd p hp R σ B arg47 M M₀ n2 j₁ j₂ x8 c h' hc hh' i a _ _ x17 hγ'
        (fun f j => hframe i f I hI j),
      hDiv x4 N q d t u hN hd p hp R σ B arg47 M M₀ n2 j₁ j₂ hM x8 i a _ _ x17 hγ'
        (fun f e he hle => h18 i f I hI e he hle),
      mem_wtLE_dep7 (inclOf_kappa10_add_one i a x17) (by linarith [h17 I])⟩
  choose R' hR1 x18 x19 using fun i I a hI => (h20 i I a hI).1
  have h22 : (d : ℝ) * kappa12MulKappa13 N q d t ≤ kappa22 N q d t u := by exact_mod_cast n1
  have h24 : (d : ℝ) * (kappa12 N q d t + kappa12MulKappa13 N q d t) ≤ kappa22 N q d t u := by exact_mod_cast h10
  have h25 : ∀ ch : Fin d → (Mon (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p
      (ModP.Fbar p))),
      (∀ i, wdeg p 1 (ch i).1 ≤ 4 * (kappa10 N q t : ℝ) + 3) →
      ∏ i, inclOfFbarPowKappa12Mul p N q d t (kappa10 N q t + 1) i (ch i).2 (D p (ModP.Fbar p) (ch i).1 (P0 i)) ∈
        (nullEqFin2 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2
            j₁ j₂)
          (absInlEq15 N q d t c h') (absZeroEqGtMul N q d t u h') (absZeroEqGtKappa12 N q d t u) 1 ⊔ relSpan p (ModP.Fbar
              p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) * wtLE p (fun _ : FinSubOne3 N q d
              (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) 1 (d * (kappa12 N q d t + (kappa14 N
                  q d t : ℝ) + kappa12MulKappa13 N q d t)) := by
    intro ch hch
    exact prod_mem_nullEq_add_one hd σ B arg47 M M₀ n2 j₁ j₂ c h' (Nat.cast_nonneg _) h22 h24 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => x18 _ _ _ _)
      (fun i => x19 _ _ _ _) (fun i => (h20 i _ _ (hch i)).2.1) (fun i => (h20 i _ _ (hch
          i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((FinSubOne3.y x.1 x.2 : FinSubOne3 N q d (kappa5 N
          t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [FinSubOne3.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, x2⟩ := mvPolynomial_fin_mem_and_of_exists_fin (p := p) (dep := (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d =>
      kappa10 N q t + 1)) (K := (ModP.Fbar p)) (nullEqFin2 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N
              q d t u) (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2 j₁ j₂)
              (absInlEq15 N q d t c h') (absZeroEqGtMul N q d t u h') (absZeroEqGtKappa12 N q d t u) 1 ⊔ relSpan p (ModP.Fbar
                  p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)))
    (fun ch : Mon (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (ModP.Fbar p))
        =>
      wdeg p 1 ch.1 ≤ 4 * (kappa10 N q t : ℝ) + 3)
    (fun i => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p) (X
        (FinSubOne3.fn235, i)) ^ kappa12 N q d t)
    (fun i ch => ev (ModP.Fbar p) (fun _ : Fin N => kappa10 N q t + 1) (sumMapFbar3 p N q d t (kappa10 N q
        t + 1) i ch.2)
      (D p (ModP.Fbar p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ kappa16 N q d t})
    (fun i h => inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p)
        (aeval ![subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₁,
            subOnePow2 (ModP.Fbar p) (fun b j' => ((FinSubOne3.y b j' : FinSubOne3 N q d (kappa5 N t)), i)) j₂] h))
    (δ₀ := d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + kappa12MulKappa13 N q d t)) (b := mulAddOneMulAdd N (kappa10 N q t)
        (kappa14 N q d t))
    (fun ch hch => h25 ch hch) ⟨(0, 0), by
      simp only [wdeg, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index, map_zero]
      positivity⟩
    (fun i x20 hNN => by
      obtain ⟨hb, h26, h27, h28, x21, x22⟩ := x5 p (ModP.Fbar p) (FinSubOne3 N q d (kappa5 N t) ×
          Fin d) N (kappa10 N q t)
        (kappa14 N q d t) (fun b j => ((FinSubOne3.y b j : FinSubOne3 N q d (kappa5 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt x9 hp) (P0 i) (γ i) (x12 i) (x13 i) (hds i) x20
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨h27, h26, h28, x21⟩, x22⟩)
  choose δ x23 x24 using fun i => (hG i).2
  refine ⟨fun i => aevalZeroOneSubMul (n2 : (ModP.Fbar p)) (h i), δ,
    fun i => ⟨aevalZero_ne_zero _ (hG i).1, aevalZero_isHomogeneous _ (x23 i), x24 i⟩, ?_⟩
  have key := inclOf_mul_inclOf_eq_gt_aevalZero_fbar hN σ B arg47 M M₀ n2 j₁ j₂ c h' f3 x11 h δ x23 x24 x2
  refine mem_mul_wtLE_dep4 _ key ?_
  have hn3 : ((d * (kappa12 N q d t + kappa14 N q d t + kappa12MulKappa13 N q d t) + d * mulAddOneMulAdd N (kappa10 N q t)
      (kappa14 N
      q d t) +
      d * kappa16 N q d t : ℕ) : ℝ) ≤ kappa22DivDef N q d t u := by exact_mod_cast zeroDefGe
  have h29 : ((d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) : ℕ) :
      ℝ) ≤ kappa22DivDef N q d t u := by
    exact_mod_cast h11
  push_cast at hn3 h29
  exact max_le (by linarith) (by linarith)

end ExplicitBounds2.SubspaceTheorem2

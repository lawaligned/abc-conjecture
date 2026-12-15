import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemSupport
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial NSSumMemAdd

section Field
variable {F : Type} [Field F] [NumberField F]

namespace NSSumMemAdd
variable {σ : Type}

theorem sumMem_mul_le_mul {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : sumMemSupport5 p ≤ a)
    (hq : sumMemSupport5 q ≤ b) : sumMemSupport5 (p * q) ≤ a * b :=
  (sumMem_mul_le_sumMem p q).trans (mul_le_mul hp hq (zero_le_sumMem3 q) ((zero_le_sumMem3 p).trans
      hp))

theorem sumMem_add_le_add {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : sumMemSupport5 p ≤ a)
    (hq : sumMemSupport5 q ≤ b) : sumMemSupport5 (p + q) ≤ a + b :=
  (sumMem_add_le_sumMem_add_sumMem p q).trans (add_le_add hp hq)

theorem sumMem_sub_le_add {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : sumMemSupport5 p ≤ a)
    (hq : sumMemSupport5 q ≤ b) : sumMemSupport5 (p - q) ≤ a + b :=
  (sumMem_sub_le_sumMem p q).trans (add_le_add hp hq)

theorem sumMem_pow_le_pow {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : sumMemSupport5 p ≤ a) (n : ℕ) :
    sumMemSupport5 (p ^ n) ≤ a ^ n :=
  (sumMem_pow_le_sumMem2 p n).trans (pow_le_pow_left₀ (zero_le_sumMem3 p) hp n)

theorem sumMem_mvPolynomial_pow_le_one (v : σ) (n : ℕ) : sumMemSupport5 ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (sumMem_pow_le_pow (sumMem_mvPolynomial_le_one2 v) n).trans (by rw [one_pow])

theorem sumMem_mvPolynomial_le_exp_logPlus (M : ℤ) : sumMemSupport5 (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (Arithmetic2.logPlus M) := by
  rw [sumMem_mvPolynomial_eq2]
  exact le_exp_logPlus M

end NSSumMemAdd

theorem le_maxOne2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ maxOneISup B := by
  unfold maxOneISup
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_maxOne {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ maxOneISup B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem sumMem_sumFin_mvPolynomial_finSub (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    sumMemSupport5 (sumFinMulDefFin (𝓞 F) B f i b : MvPolynomial (FinSubOne3 N q d r₁) (𝓞 F)) ≤ N * maxOneISup B := by
  unfold sumFinMulDefFin
  refine (sumMem_sum_mem_le4 _ _).trans ?_
  calc ∑ j : Fin N, sumMemSupport5 (C (B f i j) * X (FinSubOne3.y b j) : MvPolynomial (FinSubOne3 N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, maxOneISup B * 1 := Finset.sum_le_sum fun j _ =>
        NSSumMemAdd.sumMem_mul_le_mul (by
            rw [sumMem_mvPolynomial_eq2]; exact le_maxOne2 B f i j)
          (sumMem_mvPolynomial_le_one2 _)
    _ = N * maxOneISup B := by simp

private theorem sumMem_subOne_mvPolynomial_finSub_le_sub_one (j : Fin N) :
    sumMemSupport5 (subOnePow4 (𝓞 F) j : MvPolynomial (FinSubOne3 N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold subOnePow4
  have h1 : sumMemSupport5 ((-1 : MvPolynomial (FinSubOne3 N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (NSSumMemAdd.sumMem_pow_le_pow (a := 1) (by
        rw [sumMem_sub_eq_sumMem2]; exact sumMem_one_mvPolynomial_le) _).trans
      (by rw [one_pow])
  have h2 := sumMem_det_le_card_factorial_mul_pow (Matrix.of fun b i : Fin (N - 1) =>
    (X (FinSubOne3.y b (oneLtOne j i)) : MvPolynomial (FinSubOne3 N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact sumMem_mvPolynomial_le_one2 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := NSSumMemAdd.sumMem_mul_le_mul h1 h2
    _ = _ := one_mul _

private theorem sumMem_mul_prodMem_mvPolynomial_finSub_le_one (G : FinImpFinAddOne N q r₁ → ℕ) (g : FinImpFinAddOne N q r₁) :
    sumMemSupport5 (X (FinSubOne3.A g) * prodMemErasePowDef (𝓞 F) G g : MvPolynomial (FinSubOne3 N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold prodMemErasePowDef
  calc _ ≤ 1 * 1 := NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 _)
        ((sumMem_prod_mem_le2 _ _).trans (Finset.prod_le_one₀ (fun _ _ => zero_le_sumMem3 _)
          (fun g' _ => NSSumMemAdd.sumMem_mvPolynomial_pow_le_one _ _)))
    _ = 1 := one_mul 1

def factorialMulAddOnePow (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) * maxOneISup B *
    Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t + kappa15 N q t) * Real.exp (Arithmetic2.logPlus M₀)

theorem sumMem_absInl_le_mul {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (arg47 :
    Fin d → Fin q)
    (M M₀ : ℤ) (h6 : ℕ) (h8 : h6 ≤ d) (j₁ j₂ : Fin N) (x : FinSubOne2 N q d (kappa5 N t)) :
    sumMemSupport5 (absInlKappa13KappaMul N q d t (𝓞 F) B arg47 M M₀ h6 j₁ j₂ x) ≤ 2 * factorialMulAddOnePow N q d t B M M₀ := by
  have hH : 1 ≤ maxOneISup B := one_le_maxOne B
  have h9 : 1 ≤ Real.exp (Arithmetic2.logPlus M) := Real.one_le_exp (NSSumMemAdd.zero_le_logPlus2 M)
  have h10 : 1 ≤ Real.exp (Arithmetic2.logPlus M₀) := Real.one_le_exp (NSSumMemAdd.zero_le_logPlus2 M₀)
  have h11 : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h14 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have h15 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h14
  have h16 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have h17 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) := one_le_pow₀ (by linarith)
  have h18 : (d : ℝ) ^ (kappa13 N q d t) ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (pow_le_pow_left₀ h17 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h19 : (h6 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) :=
    (by have : (h6 : ℝ) ≤ d := by exact_mod_cast h8
        linarith : (h6 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have h20 : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have h22 : (1 : ℝ) ≤ (kappa20 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t) ≤ Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ h9 (Nat.le_add_right _ _)
  have hMg : Real.exp (Arithmetic2.logPlus M) ^ (kappa15 N q t) ≤ Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t + kappa15 N q t) :=
    pow_le_pow_right₀ h9 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t + kappa15 N q t) := one_le_pow₀ h9
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) → a₃ ≤ (kappa20 N q t : ℝ) + 1 →
      a₄ ≤ maxOneISup B → a₅ ≤ Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t + kappa15 N q
          t) → a₆ ≤ Real.exp (Arithmetic2.logPlus M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ factorialMulAddOnePow N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ x2 x3
    unfold factorialMulAddOnePow
    gcongr
  have hP1 : 1 ≤ factorialMulAddOnePow N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      h11 hD1 h22 hH hM1 h10
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show sumMemSupport5 (X (FinSubOne3.n ρ i b) - X (FinSubOne3.f670928 ρ) * sumFinMulDefFin (𝓞 F) B (arg47 ρ) i b : MvPolynomial
      (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ _
    have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.n ρ i b : FinSubOne3 N q
        d (kappa5 N t)))
      (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.f670928 ρ : FinSubOne3 N q d (kappa5 N
          t)))
        (sumMem_sumFin_mvPolynomial_finSub (d := d) (r₁ := kappa5 N t) B (arg47 ρ) i b))
    have := hP N 1 1 (maxOneISup B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one h14 hD1 h22 le_rfl hM1 h10
    exact hb.trans (by nlinarith)
  · show sumMemSupport5 (X (FinSubOne3.n' ρ) - X (FinSubOne3.f670928 ρ) * X FinSubOne3.fn55 : MvPolynomial (FinSubOne3 N q d (kappa5 N
      t)) (𝓞 F)) ≤ _
    have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.n' ρ : FinSubOne3 N q d
        (kappa5 N t)))
      (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.f670928 ρ : FinSubOne3 N q d (kappa5 N
          t)))
        (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.fn55 : FinSubOne3 N q d (kappa5 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show sumMemSupport5 (X FinSubOne3.fn235 - (∑ ρ : Fin d, X (FinSubOne3.f670928 ρ)) ^ kappa13 N q d t * X FinSubOne3.fn55 :
        MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : sumMemSupport5 (∑ ρ : Fin d, X (FinSubOne3.f670928 ρ) : MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞
          F)) ≤ d :=
        (sumMem_sum_mem_le4 _ _).trans ((Finset.sum_le_sum fun ρ _ => sumMem_mvPolynomial_le_one2 _).trans (by
            simp))
      have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.fn235 : FinSubOne3 N q d
          (kappa5 N t)))
        (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_pow_le_pow hs (kappa13 N q d t))
          (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.fn55 : FinSubOne3 N q d (kappa5 N t))))
      have := hP 1 ((d : ℝ) ^ kappa13 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          h17 _) zero_le_one zero_le_one
        zero_le_one zero_le_one h11 h18 h22 hH hM1 h10
      exact hb.trans (by nlinarith)
    · show sumMemSupport5 (X FinSubOne3.eq12 - X FinSubOne3.fn235 * ∏ g : FinImpFinAddOne N q (kappa5 N t), X (FinSubOne3.u g) ^
        kappa9MulSumSubOne N q t g :
        MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hp : sumMemSupport5 (∏ g : FinImpFinAddOne N q (kappa5 N t), X (FinSubOne3.u g) ^ kappa9MulSumSubOne N q t g :
          MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ 1 :=
        (sumMem_prod_mem_le2 _ _).trans (Finset.prod_le_one₀ (fun _ _ => zero_le_sumMem3 _)
          (fun g _ => NSSumMemAdd.sumMem_mvPolynomial_pow_le_one _ _))
      have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.eq12 : FinSubOne3 N q d
          (kappa5 N t)))
        (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.fn235 : FinSubOne3 N q d (kappa5 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show sumMemSupport5 (C (M : 𝓞 F) ^ kappa5 N t * sumFinMulDefFin (𝓞 F) B g.1 i b -
      X (FinSubOne3.u g) ^ (g.2 i : ℕ) * X (FinSubOne3.y' g i b) : MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞
          F)) ≤ _
    have hb := NSSumMemAdd.sumMem_sub_le_add
      (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_pow_le_pow
        (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOne3 N q d (kappa5 N t)) M) (kappa5 N t))
        (sumMem_sumFin_mvPolynomial_finSub (d := d) (r₁ := kappa5 N t) B g.1 i b))
      (NSSumMemAdd.sumMem_mul_le_mul
        (NSSumMemAdd.sumMem_mvPolynomial_pow_le_one (F := F) (FinSubOne3.u g : FinSubOne3 N q d (kappa5 N t)) (g.2 i : ℕ))
        (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.y' g i b : FinSubOne3 N q d (kappa5 N t))))
    have := hP N 1 1 (maxOneISup B) (Real.exp (Arithmetic2.logPlus M) ^ kappa5 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h14 hD1 h22 le_rfl hMr h10
    have e : Real.exp (Arithmetic2.logPlus M) ^ kappa5 N t * (N * maxOneISup B) =
        (N : ℝ) * 1 * 1 * maxOneISup B * Real.exp (Arithmetic2.logPlus M) ^ kappa5 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show sumMemSupport5 ((∑ g : FinImpFinAddOne N q (kappa5 N t), X (FinSubOne3.A g) * prodMemErasePowDef (𝓞 F) (kappa9MulSumSubOne N q t) g) -
        C (M : 𝓞 F) ^ kappa15 N q t : MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hs : sumMemSupport5 (∑ g : FinImpFinAddOne N q (kappa5 N t), X (FinSubOne3.A g) * prodMemErasePowDef (𝓞 F) (kappa9MulSumSubOne N q t)
          g :
          MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ kappa20 N q t :=
        (sumMem_sum_mem_le4 _ _).trans ((Finset.sum_le_sum fun g _ =>
            sumMem_mul_prodMem_mvPolynomial_finSub_le_one _ _).trans
          (by simp [kappa20, FinImpFinAddOne, Fintype.card_prod, Fintype.card_fun]))
      have hb := NSSumMemAdd.sumMem_sub_le_add hs (NSSumMemAdd.sumMem_pow_le_pow
        (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOne3 N q d (kappa5 N t)) M) (kappa15 N q t))
      have h1 := hP 1 1 (kappa20 N q t) 1 1 1 zero_le_one zero_le_one h20 zero_le_one zero_le_one
          zero_le_one
        h11 hD1 (by linarith) hH hM1 h10
      have h2 := hP 1 1 1 1 (Real.exp (Arithmetic2.logPlus M) ^ kappa15 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one h11 hD1 h22 hH hMg h10
      exact hb.trans (by nlinarith)
    · show sumMemSupport5 (C (M₀ : 𝓞 F) * subOnePow4 (𝓞 F) j₁ - X FinSubOne3.g * X FinSubOne3.a : MvPolynomial (FinSubOne3 N q
        d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := NSSumMemAdd.sumMem_sub_le_add
        (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOne3 N q d (kappa5
            N t)) M₀)
          (sumMem_subOne_mvPolynomial_finSub_le_sub_one (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
        (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.g : FinSubOne3 N q d (kappa5 N t)))
          (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.a : FinSubOne3 N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (Arithmetic2.logPlus
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h16 hD1 h22 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show sumMemSupport5 (C (M₀ : 𝓞 F) * (subOnePow4 (𝓞 F) j₂ + C (h6 : 𝓞 F) * subOnePow4 (𝓞 F) j₁) -
        X FinSubOne3.g * X FinSubOne3.fn145 : MvPolynomial (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hx := NSSumMemAdd.sumMem_add_le_add (sumMem_subOne_mvPolynomial_finSub_le_sub_one (F := F) (q := q) (d := d)
          (r₁ := kappa5 N t) j₂)
        (NSSumMemAdd.sumMem_mul_le_mul (p := (C (h6 : 𝓞 F) : MvPolynomial (FinSubOne3 N q d (kappa5 N
            t)) (𝓞 F))) (a := (h6 : ℝ))
          (by rw [sumMem_mvPolynomial_eq2]; exact le83 (F := F) h6)
          (sumMem_subOne_mvPolynomial_finSub_le_sub_one (F := F) (q := q) (d := d) (r₁ := kappa5 N t) j₁))
      have hb := NSSumMemAdd.sumMem_sub_le_add
        (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOne3 N q d (kappa5
            N t)) M₀) hx)
        (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.g : FinSubOne3 N q d (kappa5 N t)))
          (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.fn145 : FinSubOne3 N q d (kappa5 N t))))
      have := hP ((N - 1).factorial) ((h6 : ℝ) + 1) 1 1 1 (Real.exp (Arithmetic2.logPlus
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le h16 h19 h22 hH
            hM1 le_rfl
      have e : Real.exp (Arithmetic2.logPlus M₀) * (((N - 1).factorial : ℝ) + (h6 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((h6 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (Arithmetic2.logPlus M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show sumMemSupport5 (X FinSubOne3.eq36 * X FinSubOne3.a + X FinSubOne3.oneOneFinSubAbbrevFinSubEq * X FinSubOne3.fn145 - C (M₀ : 𝓞 F) : MvPolynomial
        (FinSubOne3 N q d (kappa5 N t)) (𝓞 F)) ≤ _
      have hb := NSSumMemAdd.sumMem_sub_le_add (NSSumMemAdd.sumMem_add_le_add
          (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.eq36 : FinSubOne3 N q d (kappa5 N
              t)))
            (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.a : FinSubOne3 N q d (kappa5 N t))))
          (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.oneOneFinSubAbbrevFinSubEq : FinSubOne3 N q d (kappa5 N
              t)))
            (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOne3.fn145 : FinSubOne3 N q d (kappa5 N t)))))
        (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOne3 N q d (kappa5 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (Arithmetic2.logPlus M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le h15 hD1 h22 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem mul_factorialMul_le_exp_one_add_mul {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * factorialMulAddOnePow N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + Real.log (maxOneISup B) +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.logPlus M + Arithmetic2.logPlus M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h6 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) ≤ Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ kappa6 N q := by
    have h8 : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt h8 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (kappa20 N q t : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) := by
    have hr : ((kappa5 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * kappa5 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (kappa5 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((kappa5 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (kappa5 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ kappa6 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ kappa6 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (kappa20 N q t : ℝ) = q * ((kappa5 N t : ℝ) + 1) ^ N := by
        unfold kappa20; push_cast; ring
    rw [hn, Real.exp_add]
    have h9 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((kappa5 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((kappa5 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : maxOneISup B ≤ Real.exp (Real.log (maxOneISup B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_maxOne B))).ge
  have h10 : 0 ≤ maxOneISup B := le_trans zero_le_one (one_le_maxOne B)
  have hMk : Real.exp (Arithmetic2.logPlus M) ^ (kappa5 N t + kappa15 N q t) =
      Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.logPlus M) := (Real.exp_nat_mul _ _).symm
  unfold factorialMulAddOnePow
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (kappa13 N q d t + 1) * ((kappa20 N q t : ℝ) + 1) *
         maxOneISup B *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.logPlus M) * Real.exp (Arithmetic2.logPlus M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((kappa13 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) * Real.exp (Real.log (maxOneISup
            B)) *
        Real.exp (((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * Arithmetic2.logPlus M) * Real.exp (Arithmetic2.logPlus M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def addKappa10Add (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10

theorem kappa22_eq_addKappa_pow (N q d t u : ℕ) : kappa22 N q d t u = addKappa10Add N q d t u ^ 8 := rfl

theorem le_addKappa_and_le (N q d t u : ℕ) :
    N ≤ addKappa10Add N q d t u ∧ q ≤ addKappa10Add N q d t u ∧ d ≤ addKappa10Add N q d t u ∧ kappa11 N q d t ≤ addKappa10Add N q
        d t u ∧
      kappa13 N q d t ≤ addKappa10Add N q d t u ∧ kappa21 N q d t ≤ addKappa10Add N q d t u ∧ 10 ≤ addKappa10Add N q d t u := by
  unfold addKappa10Add
  omega

theorem mul_addKappa_pow_le (N q d t u : ℕ) : 20 * addKappa10Add N q d t u ^ 4 ≤ kappa22 N q d t u := by
  rw [kappa22_eq_addKappa_pow]
  have h := (le_addKappa_and_le N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ addKappa10Add N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * addKappa10Add N q d t u ^ 4 ≤ addKappa10Add N q d t u ^ 4 * addKappa10Add N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = addKappa10Add N q d t u ^ 8 := by ring

end Field
end ExplicitBounds2.SubspaceTheorem2

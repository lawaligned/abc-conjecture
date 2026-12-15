import Arithmetic.ExplicitBounds.SubspaceTheorem.NeZeroLogPlus
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemSupport

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial NSSumMemAdd

section Field
variable {F : Type} [Field F] [NumberField F]

namespace NSSumMemAdd
variable {σ : Type}

theorem sumMem_mul_le_mul {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : sumMemSupport5 p ≤ a)
    (hq : sumMemSupport5 q ≤ b) : sumMemSupport5 (p * q) ≤ a * b :=
  (sumMem_mul_le_sumMem p q).trans (mul_le_mul hp hq (zero_le_sumMem3 q)
      ((zero_le_sumMem3 p).trans hp))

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

theorem sumMem_mvPolynomial_le_exp_logPlus (M : ℤ) : sumMemSupport5 (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤
    Real.exp (Arithmetic2.logPlus M) := by
  rw [sumMem_mvPolynomial_eq2]
  exact le_exp_logPlus M

end NSSumMemAdd

theorem le_maxOne2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ maxOneISup B := by
  unfold maxOneISup
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_maxOne {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ maxOneISup B :=
  le_max_left _ _

variable {N q d : ℕ}

private theorem sumMem_mvPolynomial_finSub_le (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N) (b : Fin (N - 1)) :
    sumMemSupport5 (fn89 (𝓞 F) B f i b : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ N * maxOneISup B := by
  unfold fn89
  refine (sumMem_sum_mem_le4 _ _).trans ?_
  calc ∑ j : Fin N, sumMemSupport5 (C (B f i j) * X (FinSubOneFinSub.y b j) : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F))
      ≤ ∑ _j : Fin N, maxOneISup B * 1 := Finset.sum_le_sum fun j _ =>
        NSSumMemAdd.sumMem_mul_le_mul
            (by rw [sumMem_mvPolynomial_eq2]; exact le_maxOne2 B f i j)
          (sumMem_mvPolynomial_le_one2 _)
    _ = N * maxOneISup B := by simp

private theorem sumMem_subOne_mvPolynomial_finSub (j : Fin N) :
    sumMemSupport5 (subOnePow3 (𝓞 F) j : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold subOnePow3
  have h1 : sumMemSupport5 ((-1 : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (NSSumMemAdd.sumMem_pow_le_pow (a := 1)
        (by rw [sumMem_sub_eq_sumMem2]; exact sumMem_one_mvPolynomial_le) _).trans
      (by rw [one_pow])
  have h2 := sumMem_det_le_card_factorial_mul_pow (Matrix.of fun b i : Fin (N - 1) =>
    (X (FinSubOneFinSub.y b (oneLtOne j i)) : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact sumMem_mvPolynomial_le_one2 _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := NSSumMemAdd.sumMem_mul_le_mul h1 h2
    _ = _ := one_mul _

private theorem sumMem_prod_mem_prodFin (G : ℕ) (s : Finset (Fin q)) :
    sumMemSupport5 (∏ f ∈ s, prodFinPow (𝓞 F) G f : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ 1 :=
  (sumMem_prod_mem_le2 _ _).trans <| Finset.prod_le_one₀ (fun _ _ => zero_le_sumMem3 _) fun _ _ =>
    (sumMem_prod_mem_le2 _ _).trans <| Finset.prod_le_one₀ (fun _ _ => zero_le_sumMem3 _) fun _ _ =>
      NSSumMemAdd.sumMem_mvPolynomial_pow_le_one _ _

private theorem sumMem_mul_prodMem_mvPolynomial (G : ℕ) (g : Fin q) :
    sumMemSupport5 (X (FinSubOneFinSub.A g) * prodMemEraseProdFinDef (𝓞 F) G g : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ 1 :=
  (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 _) (sumMem_prod_mem_prodFin G _)).trans_eq
      (one_mul 1)

def factorialMulAdd2 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (field25 N q d t + 1) * ((mulDefMulMul N q t : ℝ) + 1) * maxOneISup B *
    Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t + kappa9MulMulAdd N q t) * Real.exp (Arithmetic2.logPlus M₀)

theorem sumMem_fieldKappa_le_mul {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (h6 : ℕ) (h8 : h6 ≤ d) (j₁ j₂ : Fin N) (x : FinSubOne N q d) :
    sumMemSupport5 (fieldKappaMulMulAdd N q d t (𝓞 F) B arg47 M M₀ h6 j₁ j₂ x) ≤ 2 * factorialMulAdd2 N q d t B M M₀ := by
  have hH : 1 ≤ maxOneISup B := one_le_maxOne B
  have h9 : 1 ≤ Real.exp (Arithmetic2.logPlus M) := Real.one_le_exp (SubspaceTheorem2.NSSumMemAdd.zero_le_logPlus2 M)
  have h10 : 1 ≤ Real.exp (Arithmetic2.logPlus M₀) := Real.one_le_exp (SubspaceTheorem2.NSSumMemAdd.zero_le_logPlus2 M₀)
  have h11 : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h14 : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have h15 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h14
  have h16 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have h17 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (field25 N q d t + 1) := one_le_pow₀ (by linarith)
  have h18 : (d : ℝ) ^ (field25 N q d t) ≤ ((d : ℝ) + 1) ^ (field25 N q d t + 1) :=
    (pow_le_pow_left₀ h17 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h19 : (h6 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (field25 N q d t + 1) :=
    (by have : (h6 : ℝ) ≤ d := by exact_mod_cast h8
        linarith : (h6 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have h20 : q ≤ mulDefMulMul N q t := Nat.le_mul_of_pos_right q (by omega)
  have h22 : (0 : ℝ) ≤ mulDefMulMul N q t := Nat.cast_nonneg _
  have h24 : (1 : ℝ) ≤ (mulDefMulMul N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t) ≤ Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t + kappa9MulMulAdd N q t) :=
    pow_le_pow_right₀ h9 (Nat.le_add_right _ _)
  have hMg : Real.exp (Arithmetic2.logPlus M) ^ (kappa9MulMulAdd N q t) ≤ Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t + kappa9MulMulAdd N q t) :=
    pow_le_pow_right₀ h9 (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t + kappa9MulMulAdd N q t) := one_le_pow₀ h9
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (field25 N q d t + 1) → a₃ ≤ (mulDefMulMul N q t : ℝ) + 1 →
      a₄ ≤ maxOneISup B → a₅ ≤ Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t + kappa9MulMulAdd N q t) → a₆ ≤
          Real.exp (Arithmetic2.logPlus M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ factorialMulAdd2 N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ x2 x3
    unfold factorialMulAdd2
    gcongr
  have hP1 : 1 ≤ factorialMulAdd2 N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      h11 hD1 h24 hH hM1 h10
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show sumMemSupport5 (X (FinSubOneFinSub.n ρ i b) - X (FinSubOneFinSub.f670928 ρ) * fn89 (𝓞 F) B (arg47 ρ) i b :
        MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
    have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.n ρ i b : FinSubOneFinSub N q d))
      (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.f670928 ρ : FinSubOneFinSub N q d))
        (sumMem_mvPolynomial_finSub_le (d := d) B (arg47 ρ) i b))
    have := hP N 1 1 (maxOneISup B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
        (by linarith) zero_le_one
      zero_le_one h14 hD1 h24 le_rfl hM1 h10
    exact hb.trans (by nlinarith)
  · show sumMemSupport5 (X (FinSubOneFinSub.n' ρ) - X (FinSubOneFinSub.f670928 ρ) * X FinSubOneFinSub.fn55 : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
    have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.n' ρ : FinSubOneFinSub N q d))
      (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.f670928 ρ : FinSubOneFinSub N q d))
        (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.fn55 : FinSubOneFinSub N q d)))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show sumMemSupport5 (X FinSubOneFinSub.fn235 - (∑ ρ : Fin d, X (FinSubOneFinSub.f670928 ρ)) ^ field25 N q d t * X FinSubOneFinSub.fn55 :
          MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
      have hs : sumMemSupport5 (∑ ρ : Fin d, X (FinSubOneFinSub.f670928 ρ) : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ d :=
        (sumMem_sum_mem_le4 _ _).trans ((Finset.sum_le_sum fun ρ _ => sumMem_mvPolynomial_le_one2 _).trans
            (by simp))
      have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.fn235 : FinSubOneFinSub N q d))
        (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_pow_le_pow hs (field25 N q d t))
          (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.fn55 : FinSubOneFinSub N q d)))
      have := hP 1 ((d : ℝ) ^ field25 N q d t) 1 1 1 1 zero_le_one
          (pow_nonneg h17 _) zero_le_one zero_le_one
        zero_le_one zero_le_one h11 h18 h24 hH hM1 h10
      exact hb.trans (by nlinarith)
    · show sumMemSupport5 (X FinSubOneFinSub.eq12 - X FinSubOneFinSub.fn235 * ∏ f : Fin q, prodFinPow (𝓞 F) (mulAddSubMulAdd N q t) f :
        MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
      have hp := sumMem_prod_mem_prodFin (F := F) (N := N) (q := q) (d := d) (mulAddSubMulAdd N q t) Finset.univ
      have hb := NSSumMemAdd.sumMem_sub_le_add (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.eq12 : FinSubOneFinSub N q d))
        (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.fn235 : FinSubOneFinSub N q d)) hp)
      exact hb.trans (by nlinarith)
  · show sumMemSupport5 (C (M : 𝓞 F) ^ mulAddOne8 N q t * fn89 (𝓞 F) B g i b -
      X (FinSubOneFinSub.u g i) ^ mulAddOne8 N q t * X (FinSubOneFinSub.y' g i b) : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
    have hb := NSSumMemAdd.sumMem_sub_le_add
      (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_pow_le_pow
        (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOneFinSub N q d) M) (mulAddOne8 N q t))
        (sumMem_mvPolynomial_finSub_le (d := d) B g i b))
      (NSSumMemAdd.sumMem_mul_le_mul
        (NSSumMemAdd.sumMem_mvPolynomial_pow_le_one (F := F) (FinSubOneFinSub.u g i : FinSubOneFinSub N q d) (mulAddOne8 N q t))
        (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.y' g i b : FinSubOneFinSub N q d)))
    have := hP N 1 1 (maxOneISup B) (Real.exp (Arithmetic2.logPlus M) ^ mulAddOne8 N q t) 1
        (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h14 hD1 h24 le_rfl hMr h10
    have e : Real.exp (Arithmetic2.logPlus M) ^ mulAddOne8 N q t * (N * maxOneISup B) =
        (N : ℝ) * 1 * 1 * maxOneISup B * Real.exp (Arithmetic2.logPlus M) ^ mulAddOne8 N q t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show sumMemSupport5 ((∑ g : Fin q, X (FinSubOneFinSub.A g) * prodMemEraseProdFinDef (𝓞 F) (mulAddSubMulAdd N q t) g) -
        C (M : 𝓞 F) ^ kappa9MulMulAdd N q t : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
      have hs : sumMemSupport5 (∑ g : Fin q, X (FinSubOneFinSub.A g) * prodMemEraseProdFinDef (𝓞 F) (mulAddSubMulAdd N q t) g :
          MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ mulDefMulMul N q t :=
        (sumMem_sum_mem_le4 _ _).trans ((Finset.sum_le_sum fun g _ =>
            sumMem_mul_prodMem_mvPolynomial _ _).trans
          (by simpa using h20))
      have hb := NSSumMemAdd.sumMem_sub_le_add hs (NSSumMemAdd.sumMem_pow_le_pow
        (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOneFinSub N q d) M) (kappa9MulMulAdd N q t))
      have h1 := hP 1 1 (mulDefMulMul N q t) 1 1 1 zero_le_one zero_le_one h22 zero_le_one zero_le_one
          zero_le_one
        h11 hD1 (by linarith) hH hM1 h10
      have h2 := hP 1 1 1 1 (Real.exp (Arithmetic2.logPlus M) ^ kappa9MulMulAdd N q t) 1 zero_le_one zero_le_one zero_le_one
          zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one h11 hD1 h24 hH hMg h10
      exact hb.trans (by nlinarith)
    · show sumMemSupport5 (C (M₀ : 𝓞 F) * subOnePow3 (𝓞 F) j₁ - X FinSubOneFinSub.g * X FinSubOneFinSub.a :
          MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
      have hb := NSSumMemAdd.sumMem_sub_le_add
        (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOneFinSub N q d) M₀)
          (sumMem_subOne_mvPolynomial_finSub (F := F) (q := q) (d := d) j₁))
        (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.g : FinSubOneFinSub N q d))
          (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.a : FinSubOneFinSub N q d)))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (Arithmetic2.logPlus M₀))
          (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h16 hD1 h24 hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show sumMemSupport5 (C (M₀ : 𝓞 F) * (subOnePow3 (𝓞 F) j₂ + C (h6 : 𝓞 F) * subOnePow3 (𝓞 F) j₁) -
        X FinSubOneFinSub.g * X FinSubOneFinSub.fn145 : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
      have hx := NSSumMemAdd.sumMem_add_le_add (sumMem_subOne_mvPolynomial_finSub (F := F) (q := q) (d := d)
          j₂)
        (NSSumMemAdd.sumMem_mul_le_mul (p := (C (h6 : 𝓞 F) : MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)))
            (a := (h6 : ℝ))
          (by rw [sumMem_mvPolynomial_eq2]; exact le83 (F := F) h6)
          (sumMem_subOne_mvPolynomial_finSub (F := F) (q := q) (d := d) j₁))
      have hb := NSSumMemAdd.sumMem_sub_le_add
        (NSSumMemAdd.sumMem_mul_le_mul (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOneFinSub N q d) M₀) hx)
        (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.g : FinSubOneFinSub N q d))
          (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.fn145 : FinSubOneFinSub N q d)))
      have := hP ((N - 1).factorial) ((h6 : ℝ) + 1) 1 1 1 (Real.exp (Arithmetic2.logPlus M₀))
          (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one
              (Real.exp_pos _).le h16 h19 h24 hH hM1 le_rfl
      have e : Real.exp (Arithmetic2.logPlus M₀) * (((N - 1).factorial : ℝ) + (h6 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((h6 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (Arithmetic2.logPlus M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show sumMemSupport5 (X FinSubOneFinSub.eq36 * X FinSubOneFinSub.a + X FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq * X FinSubOneFinSub.fn145 - C (M₀ : 𝓞 F) :
          MvPolynomial (FinSubOneFinSub N q d) (𝓞 F)) ≤ _
      have hb := NSSumMemAdd.sumMem_sub_le_add (NSSumMemAdd.sumMem_add_le_add
          (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.eq36 : FinSubOneFinSub N q d))
            (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.a : FinSubOneFinSub N q d)))
          (NSSumMemAdd.sumMem_mul_le_mul (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq : FinSubOneFinSub N q d))
            (sumMem_mvPolynomial_le_one2 (F := F) (FinSubOneFinSub.fn145 : FinSubOneFinSub N q d))))
        (NSSumMemAdd.sumMem_mvPolynomial_le_exp_logPlus (σ := FinSubOneFinSub N q d) M₀)
      have := hP 2 1 1 1 1 (Real.exp (Arithmetic2.logPlus M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le h15 hD1 h24 hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem mul_factorialMul_le_exp {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) :
    2 * factorialMulAdd2 N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((field25 N q d t + 1 : ℕ) : ℝ) * d +
      (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * mulAddOne8 N q t) + Real.log (maxOneISup B) +
      ((mulAddOne8 N q t + kappa9MulMulAdd N q t : ℕ) : ℝ) * Arithmetic2.logPlus M + Arithmetic2.logPlus M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h6 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (field25 N q d t + 1) ≤ Real.exp (((field25 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hT : (mulDefMulMul N q t : ℝ) + 1 ≤ Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * mulAddOne8 N q t) := by
    have hq : mulDefMulMul N q t + 1 ≤ 2 ^ kappa6 N q :=
      lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _)
    refine le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hq) (pow_le_pow_left₀ (by norm_num) e2 _)
  have hH : maxOneISup B ≤ Real.exp (Real.log (maxOneISup B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_maxOne B))).ge
  have h8 : 0 ≤ maxOneISup B := le_trans zero_le_one (one_le_maxOne B)
  have hMk : Real.exp (Arithmetic2.logPlus M) ^ (mulAddOne8 N q t + kappa9MulMulAdd N q t) =
      Real.exp (((mulAddOne8 N q t + kappa9MulMulAdd N q t : ℕ) : ℝ) * Arithmetic2.logPlus M) := (Real.exp_nat_mul _ _).symm
  unfold factorialMulAdd2
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (field25 N q d t + 1) * ((mulDefMulMul N q t : ℝ) +
        1) * maxOneISup B *
        Real.exp (((mulAddOne8 N q t + kappa9MulMulAdd N q t : ℕ) : ℝ) * Arithmetic2.logPlus M) * Real.exp (Arithmetic2.logPlus M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((field25 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * mulAddOne8 N q t) * Real.exp
            (Real.log (maxOneISup B)) *
        Real.exp (((mulAddOne8 N q t + kappa9MulMulAdd N q t : ℕ) : ℝ) * Arithmetic2.logPlus M) * Real.exp (Arithmetic2.logPlus M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def addMulAddAdd2 (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + mulAddPowMul N q t + mulAddOne8 N q t + kappa11 N q d t + mulMulAddAdd N q d t + field25 N q d t + kappa9MulMulAdd N q t +
    mulKappa9Add N q d t + addMulMulAddDef N q d t + mulAddOneMulKappa11 N q d t u + absZeroEq12 N q d t u (d + 1) + mulAbsZeroSub N q d t u (d + 1) +
    mulKappa11Mul N q d t + mulDefMulMul N q t + 10

theorem addMul_eq_addMul_pow (N q d t u : ℕ) : addMulAddAddMulAddAdd N q d t u = addMulAddAdd2 N q d t u ^ 8 := rfl

theorem le_addMul_and_le (N q d t u : ℕ) :
    N ≤ addMulAddAdd2 N q d t u ∧ q ≤ addMulAddAdd2 N q d t u ∧ d ≤ addMulAddAdd2 N q d t u ∧ kappa11 N q d t ≤
        addMulAddAdd2 N q d t u ∧
      field25 N q d t ≤ addMulAddAdd2 N q d t u ∧ mulKappa11Mul N q d t ≤ addMulAddAdd2 N q d t u ∧ 10 ≤ addMulAddAdd2 N q d t u := by
  unfold addMulAddAdd2
  omega

theorem mul_addMul_pow_le (N q d t u : ℕ) : 20 * addMulAddAdd2 N q d t u ^ 4 ≤ addMulAddAddMulAddAdd N q d t u := by
  rw [addMul_eq_addMul_pow]
  have h := (le_addMul_and_le N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ addMulAddAdd2 N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * addMulAddAdd2 N q d t u ^ 4 ≤ addMulAddAdd2 N q d t u ^ 4 * addMulAddAdd2 N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = addMulAddAdd2 N q d t u ^ 8 := by ring

end Field
end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq

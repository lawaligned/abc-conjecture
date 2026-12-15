import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval
import Arithmetic.CoreLib.JetTheory.OneVariableImp

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem inclOf_eq_gt_add_one_mem_wtLE (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    inclOf p (fun _ : σ => m + 1) K (X l) ∈ wtLE p (fun _ : σ => m + 1) K ω b := by
  have e : inclOf p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : VarT fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [inclOf, aeval_X, ← X_pow_eq_monomial]
    simp only [genPt, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine mem_wtLE_dep_iff.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (NSEq30.wdeg_single_eq_mul_one_mul_varWt (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem one_alg_mem_wtLE : (1 : Alg K fun _ : σ => m + 1) ∈ wtLE p
    (fun _ : σ => m + 1) K ω 0 := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [wdeg]

private theorem pow_mem_wtLE {Q : Alg K fun _ : σ => m + 1} {a : ℝ}
    (hQ : Q ∈ wtLE p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ wtLE p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_alg_mem_wtLE
  | succ n ih =>
    rw [pow_succ]
    have h := mul_mem_wtLE_dep_add ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem prod_mem_wtLE_eq_gt_add_one {ι : Type} (s : Finset ι) (f : ι → Alg K fun _ : σ => m + 1)
    (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ wtLE p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ wtLE p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_alg_mem_wtLE
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_wtLE_dep_add (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem inclOf_fin_eq_gt_add_one_prod {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    inclOf p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      wtLE p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prod_mem_wtLE_eq_gt_add_one (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => inclOf p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_wtLE_dep_add (pow_mem_wtLE (inclOf_eq_gt_add_one_mem_wtLE _ le_rfl) T)
          (pow_mem_wtLE (inclOf_eq_gt_add_one_mem_wtLE _ le_rfl) κ)
  exact mem_wtLE_dep_iff.2 fun x hx => (mem_wtLE_dep_iff.1 h x hx).trans hb

section Sec147
variable (N q d t u : ℕ)

theorem absZero_addMul_mulAbs_eq : ∀ j, absZeroEq d (addMulMulAddDef N q d t) (mulAbsZeroSub N q d t u) j = absZeroEq12 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [absZeroEq, absZeroEq12, absZero_addMul_mulAbs_eq (j + 1)]
    rfl

theorem one_le_addMul2 : 1 ≤ addMulAddAddMulAddAdd N q d t u := by
  unfold addMulAddAddMulAddAdd
  exact Nat.one_le_pow _ _ (by omega)

private theorem mul_kappa9_add_kappa8_le_kappa11_and (hd : 1 ≤ d) :
    N * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t ∧ d * N ≤ kappa11 N q d t ∧ 1 ≤ kappa9 N q t + kappa8 N q := by
  have hs : 1 ≤ kappa8 N q := by unfold kappa8; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) :=
        Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) =
        2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    unfold kappa11
    omega
  unfold kappa11
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (kappa9 N q t + kappa8 N q) h1
  omega

theorem zero_le_absInl2 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : FinSubOneFinSub N q d) :
    0 ≤ absInlEq12 N q d t c h' x := by
  obtain ⟨hA, h6, hls⟩ := mul_kappa9_add_kappa8_le_kappa11_and N q d t hd
  have hA' : (N : ℝ) * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t := by exact_mod_cast hA
  have h8 : (d : ℝ) * N ≤ kappa11 N q d t := by exact_mod_cast h6
  have h9 : (1 : ℝ) ≤ kappa9 N q t + kappa8 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h10 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * field25 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ kappa9 N q t := by positivity
  have hs : (0 : ℝ) ≤ kappa8 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [absInlEq12]; norm_num
  · simp only [absInlEq12]; positivity
  · simp only [absInlEq12]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * kappa11 N q d t := by nlinarith
    linarith
  · simp only [absInlEq12]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (kappa9 N q t : ℝ) * ∑ i, c ρ i ≤ kappa9 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [absInlEq12]; positivity
  · simp only [absInlEq12]; positivity
  · simp only [absInlEq12]; positivity
  · fin_cases k <;> simp [absInlEq12] <;> positivity

end Sec147

theorem inclOf_finSub_fin_eq_gt (hR : FactPrimeCommRingFinImp) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type)
    [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (X (FinSubOneFinSub.eq36, i) * X (FinSubOneFinSub.a, i) + X (FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq, i) * X (FinSubOneFinSub.fn145, i) - C (M₀ : ModP.Fbar p)) ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) := by
  have h := hR N q d t u p R σ B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
      (one_le_addMul2 N q d t u)
  have hx : fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X FinSubOneFinSub.eq36 * X FinSubOneFinSub.a + X FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq * X FinSubOneFinSub.fn145 - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem leImp27 : LeImpImpFactPrime2 := by
  intro hS hC x2 hR N q d t u hN hd p _ hp R _ σ B arg47 M M₀ n2 j₁ j₂ x3 hj hM x4 x5 c h' hc hh
  obtain ⟨h, δ, x6, hF⟩ := hS N q d t u hN hd p hp R σ B arg47 M M₀ n2 j₁ j₂ x3 hj hM x4 x5 c
      h' hc hh
  obtain ⟨h6, hk⟩ := x2 N q d t u hN hd
  have hwa : absInlEq12 N q d t c h' FinSubOneFinSub.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : absInlEq12 N q d t c h' FinSubOneFinSub.fn145 = (1 + 1 / (4 * d)) * h' := rfl
  have h8 : absInlEq12 N q d t c h' FinSubOneFinSub.fn235 =
      (2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t := rfl
  have h9 : absInlEq12 N q d t c h' FinSubOneFinSub.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (FinSubOneFinSub N q d) (FinSubOne N q d) d (mulAddPowMul N q t) (addMulAddAddMulAddAdd N q d t u)
    (divDefEq N q d t u) (addMulMulAddDef N q d t) (d * (mulMulAddAdd N q d t + addMulMulAddDef N q d t))
    (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) absZeroEq19 (absInlEq12 N q d t c h')
        (absZeroEq24 N q d t u h')
    (absZeroEq13 N q d t u) (mulAbsZeroSub N q d t u) FinSubOneFinSub.a FinSubOneFinSub.fn145 FinSubOneFinSub.eq36 FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq M₀ (inclOfFbarProd p N q d t)
    (d * (mulMulAddAdd N q d t * ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t) +
      addMulMulAddDef N q d t * N)) h δ hd (by simp [FinSubOneFinSub.a, FinSubOneFinSub.fn145, FinSubOneFinSub.one_one]) x4
    (zero_le_absInl2 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, absZero_addMul_mulAbs_eq]
      exact le_rfl)
    (by rw [absZero_addMul_mulAbs_eq]; exact h6) hk
    (fun i => inclOf_finSub_fin_eq_gt hR p N q d t u R σ B arg47 M M₀ n2 j₁ j₂ i) x6
    (inclOf_fin_eq_gt_add_one_prod _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (inclOf_fin_eq_gt_add_one_prod _ _ _ _ _ (by
      simp only [h8, h9, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq

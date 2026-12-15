import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ProdSubEvalEq

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype

namespace ZeroLtImpPolynomialFin

theorem aeval_sum_mul_eq {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem mul_eq_mul8 {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    fn164 e v (MvPolynomial.C k * f) = (k : A) * fn164 e v f := by
  unfold fn164
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem sum_mul_eq_sum_mul {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    fn164 y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.sum_eq_sum6]
  simp only [mul_eq_mul8, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.eq222]

theorem sum_mem_eq_sum {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_eq_one_zero {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end ZeroLtImpPolynomialFin

open ZeroLtImpPolynomialFin in
theorem zeroLt28 : ZeroLtImpPolynomialFin := by
  intro struct2 polynomialFin isIntegral11 x2 B c d n m Φ π z ξ hnB hc h6 hz hd v fn94
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have h8 : 0 < B := by omega
  have h9 : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero h9.ne' (pow_ne_zero _ h8.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h10 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, x3, hinj, hsplit⟩ := isIntegral11 (z 0) d h10 hd
  obtain ⟨zc, h11⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (x3 a) := ⟨_, rfl⟩
  have h14 : ∀ a, zc a = τ (x3 a) := fun a => by rw [h11]
  have h15 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h16 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h16, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h14]
  have h17 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h15]
    exact CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.prod_sub_eval_eq zc a
  have h18 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.eq83
    rw [← h15, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h19 using h18
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h17 a)
  choose h20 h22 using hcz
  have h24 : Function.Injective zc := by rw [h11]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective h20 := fun a a' h => h24 (by rw [← h22, ← h22, h])
    simpa using Fintype.card_le_of_injective h20 this
  have h25 : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible h10).separable
  obtain ⟨R, hR⟩ := polynomialFin d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h26 : fn12 zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h15
  have h27 : fn273 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [fn273]
    rw [← h15, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h28 : fn273 x3 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [fn273]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h29 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h19]
  set w := NormedField.toAbsoluteValue ℂ with x4
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have s3 : Struct8 w B (1 / B) := (struct2 B h8).1
  set Λ : ℝ := 1 / c with h30
  have hΛ : 0 ≤ Λ := by positivity
  have h33 : Λ < 1 := by rw [h30, div_lt_one (by linarith)]; exact hcR
  have h34 : ∀ i, w (fn164 (fn273 zc) (fn12 zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (fn273 zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := fn94 i
    have e₁ : fn164 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((fn164 (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.comp_eq4 (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.aeval_comp_eq_aeval (Rat.castHom ℂ) _ (ξ i)
    rw [h27, h26, e₁, e₂, hw, hw, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.norm_eq_abs2,
        CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.norm_eq_abs2]
    have h₂ : ((c : ℚ) : ℝ) * |((fn164 (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h30, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have h35 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with h36
    have isHomogeneousSubOne2 : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [h36, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have h37 : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [aeval_sum_mul_eq, h36, ← sum_mem_eq_sum S io zc]
      simp only [h19]
      exact hz.fibre a'
    have h38 : fn164 zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [sum_mul_eq_sum_mul, h36, ← sum_mem_eq_sum S io β]
    by_contra h39
    rw [← h38] at h39
    have h₁ := h6.2 lam isHomogeneousSubOne2 ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / fn164 zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) s3 h24 hΛ h34
      (by rw [h37, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ h39, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h8.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have h40 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have isHomogeneousSubOne2 : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [aeval_sum_mul_eq, sum_eq_one_zero, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← h22 a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (h20 a)
    have h₁ := h6.2 (fun b => if b = a then (1 : ℤ) else 0) isHomogeneousSubOne2 ℂ w
        (1 / B) Λ zc β _ s3 h24 hΛ h34 hle
    rw [sum_mul_eq_sum_mul, sum_eq_one_zero, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h19 0⟩
  have h41 : ∀ b, IsIntegral ℤ (x3 b) := by
    intro b
    have eqGt5 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (x3 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.prod_sub_eval_eq x3 b
    rw [hP, eqGt5, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have p3 : NSFieldNumberField.PrimeImpNot m (τ (x3 a₀)) := by rw [← h14, ha₀]; exact hz.radical
  have e3 : ExistsEqAnd B 1 ξ := ⟨h6.1, fun lam hl => h6.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := x2 B d m F Φ τ x3 R
      (fun i : Fin d => P.coeff i) v a₀ ξ h25 e3 hinj h41 p3 h28
    (hR F x3 hsplit) fun i => (fn94 i).2
  have h42 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h43 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [h42, ← ha₀, h14]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.aeval_eq_aeval3]
  have s4 : NSFieldNumberField.SumMemFilter π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [h42, ← Finset.mul_sum, ← h29, h35 a', mul_zero]
  have h44 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have h45 : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [h42, norm_mul, Complex.norm_natCast, h29]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (h40 _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [h30]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr h45) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ h43 s4 h44
  rw [h42, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (h17 a)
  funext i
  have := congrFun h26 i
  rw [hβ₀, CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpZeroLt.zero_eq_zero31, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2

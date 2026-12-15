import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt
import Arithmetic.V.EffectiveForm.LiftPow

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open Arithmetic2.V.EffectiveForm

namespace MvPolynomialImpZeroLt

theorem aeval_comp_eq_aeval {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem comp_eq4 {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : fn164 (φ ∘ e) (φ ∘ v) f = φ (fn164 e v f) := by
  simp only [fn164, map_sum, map_mul, aeval_comp_eq_aeval, Function.comp_apply]

theorem eq222 {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    fn164 e v (MvPolynomial.X j) = v j := by
  unfold fn164
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem sum_eq_sum6 {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : fn164 e v (∑ i ∈ s, f i) = ∑ i ∈ s, fn164 e v (f i) := by
  simp only [fn164, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem primeImp {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : PrimeImpPadicNormLePadicNorm M e v f) (hM : M' ∣ M) : PrimeImpPadicNormLePadicNorm M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem add_le_and_add {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.le119 (i := 1) (show g + 2 ≤ G^[1] g from h.add_le8 g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.le_add14 (h.factorial_le_pow_add_one h₁) (h.pow_le_pow4 h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.ltLt (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem eq83 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem prod_sub_eval_eq {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem aeval_eq_aeval3 {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem norm_eq_abs2 (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem zero_eq_zero31 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : NSCommRingFintype.fn12 z 0 = 0 := by
  funext i
  simp [NSCommRingFintype.fn12]

end MvPolynomialImpZeroLt

open MvPolynomialImpZeroLt in
theorem mvPolynomial16 : NSCommRingFintype.MvPolynomialImpZeroLt := by
  intro field133 struct2 polynomialFin isIntegral11 G G' hG x2 x3 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v fn94
  set B := G (g + 2) with hB
  obtain ⟨x4, h6⟩ := add_le_and_add hG g
  have h8 : 0 < B := lt_of_lt_of_le (by omega) (hG.1.add_le8 (g + 2))
  have h9 : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.add_le8 (g + 2); omega) x4
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h10 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, h11, hinj, hsplit⟩ := isIntegral11 (z 0) d h10 rfl
  obtain ⟨zc, h14⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (h11 a) := ⟨_, rfl⟩
  have h15 : ∀ a, zc a = τ (h11 a) := fun a => by rw [h14]
  have h16 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h17 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h17, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h15]
  have h18 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h16]
    exact prod_sub_eval_eq zc a
  have h19 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply eq83
    rw [← h16, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h20 using h19
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h18 a)
  choose h22 h24 using hcz
  have h25 : Function.Injective zc := by rw [h14]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective h22 := fun a a' h => h25 (by rw [← h24, ← h24, h])
    simpa using Fintype.card_le_of_injective h22 this
  have h26 : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible h10).separable
  obtain ⟨R, hR⟩ := polynomialFin d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h27 : NSCommRingFintype.fn12 zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h16
  have h28 : NSCommRingFintype.fn273 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [NSCommRingFintype.fn273]
    rw [← h16, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h29 : NSCommRingFintype.fn273 h11 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [NSCommRingFintype.fn273]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h30 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h20]
  set w := NormedField.toAbsoluteValue ℂ with x5
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have s3 : NSCommRingFintype.Struct8 w B (1 / B) := (struct2 B h8).1
  set Λ : ℝ := 1 / G' g with h33
  have hΛ : 0 ≤ Λ := by positivity
  have h34 : Λ < 1 := by rw [h33, div_lt_one (by linarith)]; exact h9
  have h35 : ∀ f, Bounded2 B f →
      w (fn164 (NSCommRingFintype.fn273 zc) (NSCommRingFintype.fn12 zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (NSCommRingFintype.fn273 zc) f) := by
    intro f hf
    have hf' : Bounded2 (G' g) f := (field133 (Fin d) (Fin d) B (G' g) f 0).1 x4 hf
    obtain ⟨h₁, -⟩ := fn94 f hf'
    have e₁ : fn164 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((fn164 (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := comp_eq4 (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            aeval_comp_eq_aeval (Rat.castHom ℂ) _ f
    rw [h28, h27, e₁, e₂, hw, hw, norm_eq_abs2, norm_eq_abs2]
    have h₂ : ((G' g : ℚ) : ℝ) * |((fn164 (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h33, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have h36 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((field133 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (field133 (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : Bounded2 (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (field133 (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have a4 : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, h20]
      exact hz.fibre a'
    have h37 : fn164 zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [sum_eq_sum6, eq222]
    by_contra h38
    rw [← h37] at h38
    have h₁ := x2 (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / fn164 zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) h26 hx
          s3 h25 hΛ h35
      (by rw [a4, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ h38, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h8.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have h39 : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : Bounded2 (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (field133 (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((field133 (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← h24 a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (h22 a)
    have h₁ := x2 (g + 2) d ℂ w (1 / B) Λ zc β _ _ h26 hX s3 h25 hΛ h35 hle
    rw [eq222, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h20 0⟩
  have h40 : ∀ b, IsIntegral ℤ (h11 b) := by
    intro b
    have eqGt5 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (h11 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact prod_sub_eval_eq h11 b
    rw [hP, eqGt5, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have p3 : NSFieldNumberField.PrimeImpNot m (τ (h11 a₀)) := by rw [← h15, ha₀]; exact hz.radical
  have h41 : ∀ f, Bounded2 B f → PrimeImpPadicNormLePadicNorm (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    primeImp (fn94 f ((field133 (Fin d) (Fin d) _ _ f 0).1 x4 hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial x4))
  have hI := x3 (g + 2) d m F τ h11 R
      (fun i : Fin d => P.coeff i) v a₀ h26 hinj h40 p3 h29
    (hR F h11 hsplit) h41
  have h42 : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h43 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [h42, ← ha₀, h15]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, aeval_eq_aeval3]
  have h44 : NSFieldNumberField.SumMemFilter π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [h42, ← Finset.mul_sum, ← h30, h36 a', mul_zero]
  have h45 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have h46 : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast h6
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [h42, norm_mul, Complex.norm_natCast, h30]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (h39 _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [h33]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr h46) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ h43 h44 h45
  rw [h42, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (h18 a)
  funext i
  have := congrFun h27 i
  rw [hβ₀, zero_eq_zero31, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype

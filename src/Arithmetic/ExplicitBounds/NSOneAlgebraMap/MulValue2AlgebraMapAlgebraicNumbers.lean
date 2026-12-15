import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MulSubMulDerivativeSub

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]

omit [NumberField K] in
private lemma algebraMap_algebraicNumbers2_comp_algebraMap (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (a : 𝓞 K) :
    Pred36.d ((((algebraMap AlgebraicNumbers2 Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact Pred36.d.map_algebraMap _

omit [NumberField K] in
private lemma eval₂RingHom_algebraMap_algebraicNumbers2_comp (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (p : (𝓞 K)[X]) :
    Pred36.d (eval₂RingHom (((algebraMap AlgebraicNumbers2 Ω).comp ι).comp (algebraMap (𝓞 K) K)) Pred36.t p) =
      eval₂RingHom (((algebraMap AlgebraicNumbers2 Ω).comp ι).comp (algebraMap (𝓞 K) K)) Pred36.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, Pred36.eqOne4,
      algebraMap_algebraicNumbers2_comp_algebraMap, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma add_eq_add26 (P Q : (𝓞 K)[X][X]) : fn95 (P + Q) = fn95 P + fn95 Q := by
  unfold fn95
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma monomial_eq_monomial_derivative (n : ℕ) (p : (𝓞 K)[X]) : fn95 (monomial n p) =
    monomial n (derivative p) := by
  unfold fn95
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma value2_algebraMap_algebraicNumbers2_comp2 (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    Pred36.d (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y P) =
        value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (fn95 P) +
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (derivative P) * Pred36.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [value2, eval₂_add, map_add, add_eq_add26] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [monomial_eq_monomial_derivative, derivative_monomial]
    simp only [value2, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, eval₂RingHom_algebraMap_algebraicNumbers2_comp,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma value2_algebraMap_algebraicNumbers2_comp_ne (M : Struct30 K δ Λ) (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (y : Ω) :
    value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 Pred36.transcendental
  simpa [value2, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem mul_value2_algebraMap_algebraicNumbers2 (M : Struct30 K δ Λ) (ι : K →+* AlgebraicNumbers2) (Pred36 : Struct21 Ω) (y : Ω)
    (hM : M.Pred5 ι Pred36 y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.R) *
        Pred36.d (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y A / value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * Pred36.d (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.R)) *
        (value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y A / value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y
            (.C M.Δ) ^ (k + 1)) =
      value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (mulSubMulDerivativeSub M e c k A) /
        value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := value2 ((algebraMap AlgebraicNumbers2 Ω).comp ι) Pred36.t y with h6
  have hD := value2_algebraMap_algebraicNumbers2_comp_ne M ι Pred36 y
  rw [← h6] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (fn95 M.g) + ev (derivative M.g) * Pred36.d y = 0 := by
    rw [h6, ← value2_algebraMap_algebraicNumbers2_comp2, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.dvdMulDerivative
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [h6, value2, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * Pred36.d y = - (ev M.B * ev (fn95 M.g)) := by
    linear_combination ev M.B * h0 - Pred36.d y * hB
  have hC : ∀ p : (𝓞 K)[X], Pred36.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [h6, value2_algebraMap_algebraicNumbers2_comp2, derivative_C, fn95]
    simp [value2, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap AlgebraicNumbers2 Ω).comp ι).comp (algebraMap (𝓞 K) K)) Pred36.t) y P :=
    fun _ => rfl
  have h8 : Pred36.d y = -(ev M.B * ev (fn95 M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have h9 : Pred36.d (ev A) = ev (fn95 A) + ev (derivative A) * Pred36.d y := value2_algebraMap_algebraicNumbers2_comp2 ι Pred36 y A
  rw [hE (mulSubMulDerivativeSub M e c k A)]
  simp only [mulSubMulDerivativeSub, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, h9, h8]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end ExplicitBounds2.NSOneAlgebraMap

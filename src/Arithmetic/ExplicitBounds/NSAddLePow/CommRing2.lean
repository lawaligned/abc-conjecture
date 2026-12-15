import Arithmetic.ExplicitBounds.NSAddLePow.SumEvalPderiv

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open MvPolynomial

namespace CommRingImpFieldNumber

theorem aeval_eq_aeval_map {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_smul_aeval {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_eq_aeval_map, h, map_smul]

theorem pderiv_map_castRingHom_eq {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_zero_aeval_eq {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p l hp => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp ⊢

theorem mul_add_one_factorial (d : ℕ) : 2 * (d + 1).factorial ≤ addFactorialPow d := by
  unfold addFactorialPow
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end CommRingImpFieldNumber

open CommRingImpFieldNumber in
theorem commRing4 : CommRingImpFieldNumber := by
  intro hS hG d
  set 𝒮 := addSubOne (X : Fin d → MvPolynomial (Fin d) ℚ) with h6
  have h8 : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, NSEq.Pred11 2 (addFactorialPow d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, NSEq.Pred11 2 (addFactorialPow d) F ∧
      F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • 𝒮.get i :=
    fun i => (h8.2 _ (List.get_mem _ _)).2
  choose ξ x2 hξ using hF
  refine ⟨𝒮.length, ξ, h8.1.trans (mul_add_one_factorial d), x2, ?_⟩
  intro F _ _ x₀ s v hd h0 h1 fn94 x3
  set a := NSEq.coeff2 d x₀
  set c : ℚ := (d.factorial : ℚ) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 fn94 ?_ ?_
  · intro cc
    obtain ⟨γ, x4, hγ⟩ := x3 cc
    refine ⟨γ, x4, ?_⟩
    intro g hg hg0
    have h9 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries ℚ) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h6, ← hS.1, ← h9]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have h10 : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (x4 l).1.symm
    have h11 : aeval a (ξ i) = 0 := by
      rw [aeval_eq_smul_aeval (hξ i), h10, ← coeff_zero_aeval_eq, hg0, smul_zero]
    have h := hγ i h11
    rw [show aeval γ (ξ i) = c • aeval γ (𝒮.get i) by
      convert aeval_eq_smul_aeval (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  · intro f hf h14
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * eval a (𝒮.get i) := by
      rw [aeval_eq_smul_aeval (hξ i), smul_eq_mul]; rfl
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc h14⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * eval a (pderiv l (𝒮.get i)) := fun l => by
      rw [aeval_eq_smul_aeval (pderiv_map_castRingHom_eq (hξ i) l), smul_eq_mul]; rfl
    simp only [Matrix.of_apply, hx, hd', sumEvalPderiv, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end ExplicitBounds2.NS393.NSAddLePow

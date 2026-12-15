import Arithmetic.ExplicitBounds.MvPolynomialFinPolynomial.ElimEqGt

section

noncomputable section

namespace ExplicitBounds2.MvPolynomialFinPolynomial

open _root_.MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

private def ExistsPolynomialMvPolynomial (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S)
    (x : ι → S) (Θ : S) (v : Φ → S), (∀ f, field3 c x dl * v f = field8 c x Θ
        (el f)) →
      field3 c x dl ^ N * aeval (elimEqGt c x Θ v) g = field8 c x Θ a

private theorem existsPolynomial (n : ℤ) : ExistsPolynomialMvPolynomial dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun _ _ _ _ _ _ _ => by
    rw [field8, Polynomial.eval₂_C]; simp [field3]⟩

private theorem existsPolynomial2 (n : (γ ⊕ ι) ⊕ Option Φ) : ExistsPolynomialMvPolynomial dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m),
      fun _ _ _ _ _ _ _ => by simp [elimEqGt, field8, field3]⟩
  · exact ⟨0, Polynomial.X, fun _ _ _ _ _ _ _ => by simp [elimEqGt, field8]⟩
  · exact ⟨1, el f, fun _ _ _ _ _ _ fn94 => by simpa [elimEqGt] using fn94 f⟩

private theorem existsPolynomial_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : ExistsPolynomialMvPolynomial dl el g)
    (hh : ExistsPolynomialMvPolynomial dl el h) : ExistsPolynomialMvPolynomial dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v fn94 => ?_⟩
  have h1 := ha S c x Θ v fn94
  have h2 := hb S c x Θ v fn94
  simp only [field8, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, map_pow, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem existsPolynomial_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : ExistsPolynomialMvPolynomial dl el g)
    (hh : ExistsPolynomialMvPolynomial dl el h) : ExistsPolynomialMvPolynomial dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v fn94 => ?_⟩
  have h1 := ha S c x Θ v fn94
  have h2 := hb S c x Θ v fn94
  simp only [field8, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem existsPolynomial3 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : ExistsPolynomialMvPolynomial dl el g :=
  g.induction_on (existsPolynomial dl el) (fun _ _ => existsPolynomial_add dl el)
    fun _ n hp => existsPolynomial_mul dl el hp (existsPolynomial2 dl el n)

private theorem field_mod_eq_field {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : field8 c x Θ W = 0) :
    field8 c x Θ (a %ₘ W) = field8 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [field8, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

private theorem field_eq_zero3 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, field3 c x (r.coeff k) = 0) :
    field8 c x Θ r = 0 := by
  have h6 : r.map (field3 c x) = 0 := Polynomial.ext fun k => by simp [hr k]
  rw [field8, ← Polynomial.eval_map, h6, Polynomial.eval_zero]

theorem commRing15 : CommRingMvPolynomialPolynomial := by
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW x2 x3 fn94 hrel hunit hΘ hv' g hg
  rw [kerAevalMvPolynomial, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := existsPolynomial3 dl el g
  have hK := ha K c x ϑ v fn94
  rw [hg, mul_zero, ← field_mod_eq_field c x ϑ a W x3] at hK
  have x4 := x2 (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hK.symm
  have hr := field_eq_zero3 c' x' Θ _ fun k => hrel _ (x4 k)
  rw [field_mod_eq_field c' x' Θ a W hΘ, ← ha S c' x' Θ v' hv'] at hr
  exact (hunit.pow N).mul_right_eq_zero.mp hr

end ExplicitBounds2.MvPolynomialFinPolynomial

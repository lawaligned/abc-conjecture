import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Eval

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D

private def eval₂RingHomZeroOneTheoremMul {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem eval₂RingHomZeroOneTheoremMul_eval₂RingHomComp {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    eval₂RingHomZeroOneTheoremMul (eval₂RingHomComp G) = G := by
  have h : eval₂RingHomZeroOneTheoremMul.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [eval₂RingHomZeroOneTheoremMul]
    · intro j
      fin_cases j <;> simp [eval₂RingHomZeroOneTheoremMul]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem zero_lt_eval₂RingHomComp_natDegree {G : MvPolynomial (Fin 2) K} {i : K →+* AlgebraicNumbers2}
    (hG : HasLargeHeight2 (MvPolynomial.map i G)) :
    0 < (eval₂RingHomComp G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : eval₂RingHomComp G = C ((eval₂RingHomComp G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (eval₂RingHomComp G).coeff 0
  have h8 : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← eval₂RingHomZeroOneTheoremMul_eval₂RingHomComp G, hc]
    simp [eval₂RingHomZeroOneTheoremMul]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) AlgebraicNumbers2 →ₐ[AlgebraicNumbers2] Ω) :
      MvPolynomial (Fin 2) AlgebraicNumbers2 →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : AlgebraicNumbers2[X] →ₐ[AlgebraicNumbers2] Ω) : AlgebraicNumbers2[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← h8]
    exact hxy
  have h9 : a.map i = 0 := by
    by_contra h6
    exact hx ⟨_, h6, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp h9
  apply hirr.ne_zero
  rw [h8, ha0]
  simp

theorem eval₂RingHomComp_map_evalRingHom_ne {G : MvPolynomial (Fin 2) K} {i : K →+* AlgebraicNumbers2}
    (hG : HasLargeHeight2 (MvPolynomial.map i G))
    (x₀ : K) : (eval₂RingHomComp G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ eval₂RingHomComp G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have h8 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd eval₂RingHomZeroOneTheoremMul hdvd
    rw [eval₂RingHomZeroOneTheoremMul_eval₂RingHomComp] at this
    simpa [eval₂RingHomZeroOneTheoremMul] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) h8
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have h6 : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap AlgebraicNumbers2 Ω (i x₀) = 0 := by
      simpa [h6] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end ExplicitBounds2.NSOneAlgebraMap

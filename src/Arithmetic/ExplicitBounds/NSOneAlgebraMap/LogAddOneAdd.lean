import Arithmetic.ExplicitBounds.NSOneAlgebraMap.ZeroLtAndMap
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.ZeroLtEvalNatDegree
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.ResultantNatDegreeLeAdd
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.EvalMapEqEval
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.LogMaxOnePowEval
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.DvdMulDerivativeSub
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MapAlgebraMapSeparableAnd
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.OneSubAlgebraMapAlgebraicNumbers
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MapAevalToRingHomSeparable
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.EvalCoeffEvalEq

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D

private theorem sized2 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : Sized P n Λ) (hΛ : Λ ≤ Λ') : Sized P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem field165 (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h8 : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h8 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have h9 : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have x2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have h10 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have h11 : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [h11]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have h6 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_add_one_add (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have h8 : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) h8
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem add_pow_mul_add (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem zero_le12 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem zero_eq_zero2 {K : Type} [Field K] [NumberField K] : AbcStatement2.ht (0 : K) = 0 := by
  simp [AbcStatement2.ht, Height.logHeight₁_zero]

theorem le_add_pow_mul_of_exists_struct (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers2)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : HasLargeHeight2 (MvPolynomial.map i G))
    (hH : ∀ m, AbcStatement2.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (h8 : ∀ field53, Real.log (max 1 (house ((G₀.coeff field53 : 𝓞 K) : K))) ≤ L) :
    ∃ (M : Struct30 K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers2 Ω)
        (C : Struct21 Ω)
      (y : Ω) (g : ℕ), M.Pred5 i C y ∧ C.Place2OneLt ∧ 2 ≤ g ∧ Genus2 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement2.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value2 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement2.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement2.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, x2⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgebraicNumbers2 := i.comp (algebraMap (𝓞 K) K) with h9
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with h10
  have h11 : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h10, h9, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have h14 : Irreducible F := by
    rw [h11]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have h15 : MvPolynomial.aeval ![x, y] F = 0 := by rw [h11, map_mul, hxy, mul_zero]
  have h16 : HasLargeHeight2 (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨h14, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, h15, hg2, x2⟩
  have h17 : 0 < (eval₂RingHomComp G₀).natDegree := by
    have h := zero_lt_eval₂RingHomComp_natDegree h16
    rwa [eval₂RingHomComp_map_eq_eval₂RingHomComp, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have h18 : (eval₂RingHomComp F).natDegree = (eval₂RingHomComp G₀).natDegree := by
    rw [h10, eval₂RingHomComp_map_eq_eval₂RingHomComp, natDegree_map_eq_of_injective hfK]
  have h19 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have h20 : (eval₂RingHomComp G₀).natDegree ≤ δ := (eval₂RingHomComp_natDegree_le_totalDegree G₀).trans h19
  have hδ1 : 1 ≤ δ := h17.trans_le h20
  have h22 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, zero_eq_zero2] at h
  obtain ⟨e, he, hlead, hsep⟩ := le_mul_pow_add G₀ i δ h19 h14 h17
  obtain ⟨C, h24, h25⟩ := and14 F x y (e : AlgebraicNumbers2) hx hgen h15 h14
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap AlgebraicNumbers2 Ω) e]
    exact isAlgebraic_algebraMap _
  have h26 : C.t = (x - (e : Ω))⁻¹ := by rw [h24, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [h26]; exact mul_inv_cancel₀ hxe
  set g := powEval₂RingHomCompNatDegree δ (e : 𝓞 K) G₀ with x3
  have m2 : g.Monic := powEval_monic δ _ G₀
  have h27 : g.natDegree = (eval₂RingHomComp G₀).natDegree := powEval_natDegree_eq_eval₂RingHomComp δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := powEval_coeff_natDegree_le _ h19
  have hsize := log_max_one_powEval G₀ h19 hL h8 he
  set h28 : K →+* Ω := (algebraMap AlgebraicNumbers2 Ω).comp i with hφ
  have h29 : (eval₂RingHomComp G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt h17)
  have h30 : (eval₂RingHomComp G₀).leadingCoeff.eval₂ (h28.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((eval₂RingHomComp G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have h33 : (eval₂RingHomComp G₀).leadingCoeff.eval₂ (h28.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [h30]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr h29, h⟩
  set a : Ω := (eval₂RingHomComp G₀).leadingCoeff.eval₂ (h28.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with x4
  have ha0 : a ≠ 0 := mul_ne_zero h33 (pow_ne_zero _ (by rw [h26]; exact inv_ne_zero hxe))
  have hax : a ∈ AlgebraicNumbers2⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [h30]; exact algebra_adjoin_le_adjoin AlgebraicNumbers2 {x} (aeval_mem_adjoin_singleton AlgebraicNumbers2 x)
    · rw [h26]; exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers2 x)
          (IntermediateField.natCast_mem _ e))
  have h34 : MvPolynomial.eval₂ (h28.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (h28.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, h10, MvPolynomial.eval₂_map]; rfl
    rw [← h, h15]
  have h35 : value2 h28 C.t (a * y) g = 0 := by
    rw [value2_eval₂RingHomComp_eval₂_comp h28 G₀ h19 h17 e x y C.t htx, h34, mul_zero]
  have hadj : AlgebraicNumbers2⟮C.t, a * y⟯ = ⊤ := by
    have h := algebraicNumbers2_sub_algebraMap2 x y a (e : AlgebraicNumbers2) hgen ha0 hax
    rwa [← h24] at h
  have h36 : Function.Injective (aeval C.t : AlgebraicNumbers2[X] →ₐ[AlgebraicNumbers2] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (h28.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h9, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact h35
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.finrankAlgebraicNumbers2Def := by
    rw [natDegree_map_eq_of_injective hfK, h27, h25, h18]
  have h37 := map_aeval_toRingHom_separable C (g.map (mapRingHom f)) (m2.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at h37
  obtain ⟨x5, h6, h1, h2, h3⟩ := field165 δ hδ1 L hL
  obtain ⟨B, Δ, h38, hΔ, x6, x7⟩ := dvd_mul_derivative_sub g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) x5 m2
    (by rw [h27]; exact h17) (by rw [h27]; exact h20) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), h36.comp hfK, h37⟩
  obtain ⟨R, x8, x9, x10⟩ := map_algebraMap_separable_and Δ (2 * δ ^ 3) _ h6 hΔ x7
  have h39 : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have s3 : Sized g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [h27]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h27]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, m2, by rw [h27]; exact h20, hw, h38, hΔ, x8, x9,
    ⟨s3, sized2 x6 h2, sized2 x7 h2, sized2 x10 h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨h35, hadj, h25.trans (h18.trans h27.symm)⟩,
        ?_, hg2, x2, ?_⟩
  ·
    intro v fn94
    have hv' : v.1 (x - algebraMap AlgebraicNumbers2 Ω e) < 1 := by
      rw [h24, map_inv₀] at fn94; exact (one_lt_inv_iff₀.mp fn94).2
    have h40 : (eval₂RingHomComp F).leadingCoeff.eval (e : AlgebraicNumbers2) ≠ 0 := by
      rw [h10, eval₂RingHomComp_map_eq_eval₂RingHomComp, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have x11 : ((eval₂RingHomComp F).map (evalRingHom (e : AlgebraicNumbers2))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [h10, eval₂RingHomComp_map_eq_eval₂RingHomComp, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h9]
    have h := one_sub_algebraMap_algebraicNumbers2 F x y (e : AlgebraicNumbers2) hgen h15 h40 x11 v hv'
    rw [h24, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have h41 := le_add_pow_mul G δ H hδ hH P hP (eval₂RingHomComp_map_evalRingHom_ne hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : AbcStatement2.ht (P 0) ≤ 2 * δ + 2 := by
        have h := add_inv_le_add e (0 : K)
        rw [inv_zero, add_zero, zero_eq_zero2, zero_add] at h
        rw [hPe]; linarith [log_add_one_add e δ he]
      exact h41.trans (add_pow_mul_add δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (eval₂RingHomComp G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have e3 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show value2 (RingHom.id K) _ _ g = 0
        rw [value2_eval₂RingHomComp_eval₂_comp (RingHom.id K)        G₀ h19 h17 e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            e3, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : AbcStatement2.ht (P 0) ≤ AbcStatement2.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := add_inv_le_add e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_add_one_add e δ he]
        have hA : 1 ≤ H + 1 + AbcStatement2.ht (P 0 - e)⁻¹ := by linarith [zero_le12 (P 0 - e)⁻¹]
        calc AbcStatement2.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + AbcStatement2.ht (P 0)) := h41
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + AbcStatement2.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := add_pow_mul_add δ hA le_rfl

end ExplicitBounds2.NSOneAlgebraMap

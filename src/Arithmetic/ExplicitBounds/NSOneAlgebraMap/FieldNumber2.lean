import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def
import Arithmetic.ExplicitBounds.NSLeExpSub.AevalDerivativeMinpolyMul
import Arithmetic.ExplicitBounds.NSLeExpSub.FinrankVariableSubPointOfSub
import Arithmetic.ExplicitBounds.NSLeExpSub.OneAevalDerivativeMul

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private theorem zero_le_of_exists_one {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω] [NS287.V.Struct69 AlgebraicNumbers2 Ω] {t : Ω}
    (ht : Transcendental AlgebraicNumbers2 t) (v : NS287.V.fn3 AlgebraicNumbers2 Ω) (fn94 : 0 ≤ v.fn66 t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : NS287.V.fn3 AlgebraicNumbers2 Ω, 0 ≤ P.fn66 t → 0 ≤ P.fn66 T := by
  classical
  set E : NS287.V.impVariableDef AlgebraicNumbers2 Ω := (2 * NS287.V.existsGenus2Zero AlgebraicNumbers2 Ω + 1) • (NS287.V.varWt AlgebraicNumbers2 t)⁻ with h6
  have h8 : ∀ P : NS287.V.fn3 AlgebraicNumbers2 Ω, 0 ≤ P.fn66 t → E P = 0 := fun P hP => by
    have h1 : (NS287.V.varWt AlgebraicNumbers2 t)⁻ P = (NS287.V.varWt AlgebraicNumbers2 t P)⁻ := rfl
    rw [h6, Finsupp.smul_apply, h1, NS287.V.varWt_eq, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (NS287.V.existsGenus2Zero AlgebraicNumbers2 Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := NS287.V.degree_eq_finrank (k := AlgebraicNumbers2) ht
    have : FiniteDimensional AlgebraicNumbers2⟮t⟯ Ω := NS287.V.finiteDimensional4 ht
    have h2 : 0 < finrank AlgebraicNumbers2⟮t⟯ Ω := finrank_pos
    rw [h6, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := ExplicitBounds2.NSLeExpSub.finrankVariable_sub_pointOf_sub hE v v
  have h3 := (NS287.V.finrankVariable_sub_pointOf_le_finrankVariable E v).2
  have hnle : ¬ NS287.V.eqGtEq4 (E - NS287.V.pointOf v) ≤ NS287.V.eqGtEq4 (E - NS287.V.pointOf v - NS287.V.pointOf v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [NS287.V.finrankVariableDef] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [NS287.V.one_eq_exp2 hT hT', Finsupp.sub_apply, h8 v fn94, Finsupp.single_eq_same]
    rfl
  · have h9 : T ∈ NS287.V.eqGtEq4 E :=
      NS287.V.eqGt_le_eqGt3 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := NS287.V.mem_eqGt_iff_one.1 h9 P
    rw [h8 P hP, WithZero.exp_zero] at this
    exact (NS287.V.fn3.zero_le_le P T).2 this

theorem fieldNumber64 : FieldNumberFieldStruct4 := by
  intro K _ _ δ Λ M i Ω _ _ fn197 y v b e hgen h6 x2
  classical
  have : NS287.V.Struct69 AlgebraicNumbers2 Ω := ⟨⟨fn197.t, fn197.transcendental, fn197.finite⟩⟩
  have : FiniteDimensional AlgebraicNumbers2⟮fn197.t⟯ Ω := fn197.finite
  have ht : ExplicitBounds2.NSLeExpSub.TranscendentalAndIsSeparable AlgebraicNumbers2 fn197.t := ⟨fn197.transcendental, inferInstance⟩
  let w : NS287.V.fn3 AlgebraicNumbers2 Ω := v
  set ψ : 𝓞 K →+* AlgebraicNumbers2 := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : AlgebraicNumbers2[X][X] →+* Ω := eval₂RingHom (aeval fn197.t).toRingHom y with h8
  have h9 : (aeval fn197.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap AlgebraicNumbers2 Ω).comp i).comp (algebraMap (𝓞 K) K)) fn197.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have h10 : ∀ P, value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) fn197.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [h8, coe_eval₂RingHom, eval₂_map, h9]
    rfl
  set h11 : AlgebraicNumbers2[X][X] := M.g.map (mapRingHom ψ) with hgk
  set h14 : AlgebraicNumbers2[X][X] := M.B.map (mapRingHom ψ) with x3
  set x4 : AlgebraicNumbers2[X] := M.Δ.map ψ with x5
  set x6 : Ω := aeval fn197.t x4 with h15
  have hgm : h11.Monic := M.monic.map _
  have hN : h11.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev h11 = 0 := by rw [← h10]; exact hgen.1
  have h16 : ∀ q : AlgebraicNumbers2[X], ev (C q) = aeval fn197.t q := fun q => by
    rw [h8, coe_eval₂RingHom, eval₂_C]; rfl
  have h17 : value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) fn197.t y (.C M.Δ) = x6 := by
    rw [h10, Polynomial.map_C, h16]; rfl
  have h18 : x6 = ev h14 * ev (derivative h11) := by
    obtain ⟨Q, hQ⟩ := M.dvdMulDerivative
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← x3, h16, sub_eq_zero] at this
    rw [this]
    rfl
  have h19 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have h20 : x4 ≠ 0 := (Polynomial.map_ne_zero_iff h19).2 M.ne_zero
  have h22 : x6 ≠ 0 := fun h => fn197.transcendental ⟨x4, h20, h⟩
  have h24 : IsIntegral (Algebra.adjoin AlgebraicNumbers2 {fn197.t}) y := by
    let ρ : AlgebraicNumbers2[X] →+* Algebra.adjoin AlgebraicNumbers2 {fn197.t} :=
      (aeval (⟨fn197.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers2 fn197.t⟩ :
          Algebra.adjoin AlgebraicNumbers2 {fn197.t})).toRingHom
    refine ⟨h11.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin AlgebraicNumbers2 {fn197.t}) Ω).comp ρ = (aeval fn197.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (ExplicitBounds2.NSLeExpSub.zero_le_of_isIntegral_adjoin ht y).1 h24
  have hvt : w.1 fn197.t ≤ 1 := by
    have h1 : w.1 (fn197.t - algebraMap AlgebraicNumbers2 Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, h6.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (NS287.V.one_algebraMap_le_one2 w b)
  have hvy : w.1 y ≤ 1 := (NS287.V.fn3.zero_le_le w y).1 (hy w ((NS287.V.fn3.zero_le_le w _).2 hvt))
  obtain ⟨T, h25, x7⟩ := zero_le_of_exists_one fn197.transcendental w
      ((NS287.V.fn3.zero_le_le w _).2 hvt)
  let L := AlgebraicNumbers2⟮fn197.t⟯
  let f3 : AlgebraicNumbers2[X] →+* L := (aeval (AdjoinSimple.gen AlgebraicNumbers2 fn197.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp f3 = (aeval fn197.t).toRingHom := RingHom.ext fun q => by
    simp [f3, ← aeval_algebraMap_apply]
  set gt : L[X] := h11.map f3 with hgt
  have h26 : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have h27 : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective AlgebraicNumbers2
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have h28 : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map f3)
      (minpoly.dvd L y h26) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, h27,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative h11) := by
    rw [h28, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := ExplicitBounds2.NSLeExpSub.aeval_derivative_minpoly_mul ht hy hgen.2.1 T x7
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin AlgebraicNumbers2 {fn197.t, y}, ∃ F : AlgebraicNumbers2[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [h16, aeval_X]⟩
      · exact ⟨X, by rw [h8, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [h16, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨x8, hF0⟩ := hrep _ hE
  have hP : x6 * T = ev (h14 * x8) := by rw [map_mul, hF0, h18]; ring
  have h29 : ∀ F : AlgebraicNumbers2[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [h8, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (NS287.V.one_aeval_le_one2 w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : AlgebraicNumbers2[X][X], ev F ∈ Algebra.adjoin AlgebraicNumbers2 {fn197.t, y} := fun F => by
    rw [h8, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton AlgebraicNumbers2 fn197.t)
    · exact Algebra.subset_adjoin (by simp)
  have h30 : w.fn66 (fn197.t - algebraMap AlgebraicNumbers2 Ω b) = e := by
    rw [NS287.V.eq_sub3 (n := -(e : ℤ)) h6.2, neg_neg]
  have h33 : w.fn66 T = 1 := by rw [NS287.V.eq_sub3 h25, neg_neg]
  have h34 : T ≠ 0 := fun h => by simp [h, NS287.V.fn3.fn66] at h33
  have h35 : x4.eval b = 0 := by
    by_contra h36
    set x9 := ExplicitBounds2.NSLeExpSub.existsDerivationEq AlgebraicNumbers2 w.u with hDz
    have h37 : w.1 x6 = 1 := by
      have h38 := modByMonic_add_div x4 (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at h38
      have hsplit : x6 = algebraMap AlgebraicNumbers2 Ω (x4.eval b) +
          (fn197.t - algebraMap AlgebraicNumbers2 Ω b) * aeval fn197.t (x4 /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [h15, ← h38]
        simp
      have h1 : w.1 (algebraMap AlgebraicNumbers2 Ω (x4.eval b)) = 1 := w.2.2 _ h36
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, h6.2]
      refine (mul_le_of_le_one_right' (NS287.V.one_aeval_le_one2 w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h39 : w.1 (x9 fn197.t) < 1 := by
      have h0 : fn197.t - algebraMap AlgebraicNumbers2 Ω b ≠ 0 := fun h => by
        have := h6.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := ExplicitBounds2.NSLeExpSub.one_existsDerivation_le_exp w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, h30] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h40 : ∀ q : AlgebraicNumbers2[X], w.1 (x9 (aeval fn197.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (NS287.V.one_aeval_le_one2 w hvt _)).trans_lt h39
    have h41 : w.1 (x9 y) < 1 := by
      have hd := ExplicitBounds2.NSLeExpSub.aeval_sub_aeval_derivative x9 gt y
      rw [h26, map_zero, zero_sub, ← h28, hgy, h28] at hd
      have hsum : w.1 (ev (derivative h11) * x9 y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval fn197.t (h11.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (h11.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (h40 _)
      have : w.1 (x6 * x9 y) < 1 := by
        rw [h18, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (h29 _)).trans_lt hsum
      rwa [map_mul, h37, one_mul] at this
    let S : Subalgebra AlgebraicNumbers2 Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (x9 f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨NS287.V.one_algebraMap_le_one2 w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have h42 : Algebra.adjoin AlgebraicNumbers2 {fn197.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, h39⟩
      · exact ⟨hvy, h41⟩)
    have h43 := h42 (hmem (h14 * x8))
    have h44 : x6 ∈ S := by rw [h15, ← h16]; exact h42 (hmem _)
    rw [← hP] at h43
    have h45 : w.1 (x9 T) = 1 := by
      obtain ⟨h1, h2⟩ := ExplicitBounds2.NSLeExpSub.existsDerivation_ne_zero_and w h34
          (by rw [h33, Int.cast_one]; exact one_ne_zero)
      rw [NS287.V.fn3.one_eq10 w h1, h2, h33, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * x9 x6) < w.1 (x6 * x9 T) := by
      rw [map_mul, map_mul, h37, h45, one_mul]
      have h46 : w.1 T ≤ 1 := by rw [h25, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' h46).trans_lt h44.2
    have := h43.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      h37, h45, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [value2, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact h35
  set W : AlgebraicNumbers2[X] := x4 * (X - Polynomial.C b) with hW
  have h47 : W ≠ 0 := mul_ne_zero h20 (X_sub_C_ne_zero b)
  have h48 : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul h20 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : x4.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have h49 : aeval fn197.t W = x6 * (fn197.t - algebraMap AlgebraicNumbers2 Ω b) := by simp [hW, h15]
  set R := (h14 * x8) %ₘ h11 with hR
  have h50 : h11 ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have h51 : R.natDegree < h11.natDegree := natDegree_modByMonic_lt _ hgm h50
  have h52 : ev (h14 * x8) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (h14 * x8) h11]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range h11.natDegree, aeval fn197.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range h11.natDegree, aeval fn197.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval fn197.t W * h := by
    rw [h8, coe_eval₂RingHom, eval₂_eq_sum_range' _ h51, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have h53 : s / x6 = T + -((fn197.t - algebraMap AlgebraicNumbers2 Ω b) * h) := by
    have h1 : x6 * T = s + x6 * (fn197.t - algebraMap AlgebraicNumbers2 Ω b) * h := by rw [hP, h52, hsplit, h49]
    rw [div_eq_iff h22]
    linear_combination (-1 : Ω) * h1
  have h54 : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (NS287.V.one_aeval_le_one2 w hvt _) (pow_le_one' hvy _)
  have h55 : w.1 (s / x6) = exp (-1) := by
    rw [h53, w.1.map_add_eq_of_lt_left, h25]
    rw [Valuation.map_neg, map_mul, show w.1 (fn197.t - _) = v.1 _ from rfl, h6.2, h25]
    refine (mul_le_of_le_one_right' h54).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have h56 : s ∈ Submodule.span AlgebraicNumbers2
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => fn197.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have h57 : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have h58 : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ h47)).trans_le h48
    rw [aeval_eq_sum_range' h58, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, h57⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers2).1 h56
  refine ⟨c, ?_⟩
  rw [hc, h17]
  exact h55

end ExplicitBounds2.NSOneAlgebraMap

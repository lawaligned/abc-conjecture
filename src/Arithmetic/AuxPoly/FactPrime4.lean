import Arithmetic.AuxPoly.WdegOneLe

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

section
variable {d n : ℕ}

private theorem injective_oneDef_eq (l : Fin d) : Function.Injective (oneDef (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, fn94⟩ h
  have hj : j = j' := congrArg (fun v : VarT (constDep d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem injective_mon_constDep_one (l : Fin d) (b : Mon (constDep d n)) :
    Function.Injective fun I : Mon (constDep 1 n) => b + mapDomain (oneDef l) I :=
  (add_right_injective b).comp (mapDomain_injective (injective_oneDef_eq l))

private theorem mapDomain_oneDef_eq_zero {l : Fin d} (I : Mon (constDep 1 n)) {v : VarT (constDep d n)} (fn94 : v.1.1 ≠ l) :
    mapDomain (oneDef l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => fn94 (hu ▸ rfl)

private theorem add_mapDomain_oneDef_eq {l : Fin d} {e b : Mon (constDep d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : Mon (constDep 1 n)} :
    e + mapDomain (oneDef l) J = b + mapDomain (oneDef l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : Mon (constDep d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (oneDef l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have tendstoAtTop : J = I := by
    ext u
    have := DFunLike.congr_fun h (oneDef l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (injective_oneDef_eq l)] using this
  subst tendstoAtTop
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem monomial_mul_rename_oneDef {K : Type} [Field K] {l : Fin d} {e b : Mon (constDep d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : Alg K (constDep 1 n))
    (I : Mon (constDep 1 n)) :
    (monomial e r * rename (oneDef l) R).coeff (b + mapDomain (oneDef l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    add_mapDomain_oneDef_eq he hb]
  by_cases h6 : e = b
  · simp only [h6, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h6]

private theorem eq_filter_eq_gt_one_ne_add (l : Fin d) (a : Mon (constDep d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (oneDef l) (comapDomain (oneDef l) a (injective_oneDef_eq l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases fn94 : v.1.1 = l
  · let u : VarT (constDep 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : oneDef l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at fn94
      subst fn94
      rfl
    simp only [fn94, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (injective_oneDef_eq l), comapDomain_apply]
  · simp only [fn94, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapDomain_oneDef_eq_zero _ fn94, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem translate_intPt_single_eq {l : Fin d} (z : ℤ) {v : VarT (constDep d n)} (fn94 : v.1.1 ≠ l) :
    translate _ K (intPt p K (Pi.single l z)) (X v) = X v := by
  rw [_root_.CoreLib.JetTheory.Jet.translate, eq_one_coeff_one, Pi.add_apply, WittPt.map_intPt_eq_intPt, intPt, Pi.single_eq_of_ne fn94, Int.cast_zero, zero_add, genPt,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem translate_intPt_single_monomial {l : Fin d} (z : ℤ) {e : Mon (constDep d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : translate _ K (intPt p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v fn94 => by rw [map_pow, translate_intPt_single_eq z (he v fn94)]

private theorem translate_intPt_single_rename (l : Fin d) (z : ℤ) (R : Alg K (constDep 1 n)) :
    translate _ K (intPt p K (Pi.single l z)) (rename (oneDef l) R) =
      rename (oneDef l) (translate _ K (intPt p K fun _ => z) R) := by
  have key : (translate (constDep d n) K (intPt p K (Pi.single l z))).comp (rename (oneDef (n := n) l)) =
      (rename (oneDef (n := n) l)).comp (translate (constDep 1 n) K (intPt p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, _root_.CoreLib.JetTheory.Jet.translate, _root_.CoreLib.JetTheory.Jet.translate, eq_one_coeff_one, eq_one_coeff_one]
    have hw : WittVector.map (rename (oneDef (n := n) l) : Alg K (constDep 1 n) →ₐ[K] Alg K (constDep d n)).toRingHom
        ((WittPt.map (C : K →+* Alg K (constDep 1 n)) (intPt p K fun _ => z) + genPt p (constDep 1 n) K : WittPt p (Fin 1) _) u.1.1) =
        (WittPt.map (C : K →+* Alg K (constDep d n)) (intPt p K (Pi.single l z)) + genPt p (constDep d n) K : WittPt p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, WittPt.map_intPt_eq_intPt, WittPt.map_intPt_eq_intPt, intPt, intPt, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, genPt, genPt, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (oneDef l) _
      · exact map_zero (rename (oneDef (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem factPrime63 : FactPrimeFieldFinMon := by
  intro p _ K _ d n l b hb
  let c : Alg K (constDep d n) →ₗ[K] Alg K (constDep 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : Mon (constDep 1 n) => b + mapDomain (oneDef l) I) (injective_mon_constDep_one l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : Mon (constDep d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : Alg K (constDep 1 n)),
      c (monomial e r * rename (oneDef l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (oneDef l) R).coeff (b + mapDomain (oneDef l) I) = _
    rw [monomial_mul_rename_oneDef he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := eq_filter_eq_gt_one_ne_add l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v fn94
      rw [support_filter, Finset.mem_filter] at fn94
      exact fn94.2
    have h6 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (oneDef l) (monomial (comapDomain (oneDef l) a (injective_oneDef_eq l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h6, map_mul, translate_intPt_single_monomial z hoff, translate_intPt_single_rename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end Arithmetic2.AuxPoly

import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE
import Arithmetic.CoreLib.JetTheory.OneVariableImp

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial ExplicitBounds2.Jet
open CoreLib.JetTheory.Jet.NSEq30 (oneVariableImp eq_gt_genPt_eq map_rename_oneVariable_alg rename_oneVariable_mem_wtLE
  wdeg_mapDomain_oneVariable_eq wdeg_single_eq_mul_one_mul_varWt)
open CoreLib.ModP (Fbar)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {arg9 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem eq_gt_eq_dep_comp_rename_oneVariable (φ : κ → ι) (h : ∀ k, arg9 k = dep (φ k)) (z : WittPt p ι S) :
    ev K arg9 (fun k => z (φ k)) = (ev K dep z).comp (rename (oneVariableImp φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, eq_one_coeff_one]; rfl

private theorem rename_mem_wtGE (φ : κ → ι) (h : ∀ k, arg9 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : Alg K arg9} (hQ : Q ∈ wtGE p arg9 K (fun k => ω (φ k)) γ) :
    rename (oneVariableImp φ h) Q ∈ wtGE p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ wdeg p ω _
  rw [wdeg_mapDomain_oneVariable_eq]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem inclOf_addOne_map_castRingHom (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) ℤ) :
    inclOf p (addOneAbbrev r m) K (map (Int.castRingHom K) f) =
      (aeval (genPt p (addOneAbbrev r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (Alg K (addOneAbbrev r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Alg K (addOneAbbrev r m)) p := ExpChar.prime Fact.out
  have h : (inclOf p (addOneAbbrev r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Alg K (addOneAbbrev r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (genPt p (addOneAbbrev r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, inclOf, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem inclOf_addOne_fbar_map (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    inclOf p (addOneAbbrev r m) (Fbar p) (map (Int.castRingHom _) (Arithmetic2.NSFactPrimeField.rel r j)) ∈
      relSpanAddOne p (Fbar p) r m k := by
  have : CharP (Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Fbar p)).injective p
  let v : VarT fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Alg (Fbar p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have h6 : wdeg p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [wdeg_single_eq_mul_one_mul_varWt, varWt]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_wtGE_dep_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, h6]
  · refine (mem_wtLE_dep_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, h6]
    exact_mod_cast hk
  · rw [inclOf_addOne_map_castRingHom, AlgHom.toLinearMap_apply, map_pow, eq_one_coeff_one]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem eqGt_eq_rename_oneVariable :
    eqGtGenPt p K d r m i = rename (oneVariableImp (fun y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r => (y, i)) (arg9 := addOneAbbrev r m)
      (dep := addOneSection d r m) fun _ => rfl) :=
  eq_gt_genPt_eq (p := p) _

private theorem map_eqGt_toRingHom_genPt_addOne_eq_genPt (y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    WittVector.map (eqGtGenPt p K d r m i).toRingHom (genPt p (addOneAbbrev r m) K y) =
      genPt p (addOneSection d r m) K (y, i) := by
  rw [eqGt_eq_rename_oneVariable]
  exact map_rename_oneVariable_alg _ y

private theorem map_eqGt_alg_addOne :
    WittPt.map (eqGtGenPt p K d r m i : Alg K (addOneAbbrev r m) →+* Alg K (addOneSection d r m))
      (relPt p K r m) = fun j => aevalEqGtGenPtRel p K d r m (j, i) := by
  funext j
  unfold WittPt.map relPt aevalEqGtGenPtRel
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact map_eqGt_toRingHom_genPt_addOne_eq_genPt p K d r m i y

end Copy

theorem relSpan_fbar_map_eqGt (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (relSpanAddOne p (Fbar p) r m k).map (eqGtGenPt p (Fbar p) d r m i).toLinearMap ≤
      relSpanAddOneAevalEqDef p (Fbar p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := oneVariableImp (fun j : Fin 7 => (j, i)) (arg9 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨rename_mem_wtGE (ω := 1) _ _ hA.1, rename_oneVariable_mem_wtLE (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, eq_map_ringHom,
    map_eqGt_alg_addOne, eq_gt_eq_dep_comp_rename_oneVariable (arg9 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem eqGt_inclOf_addOne_eq (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) (Fbar p)) :
    eqGtGenPt p _ d r m i (inclOf p (addOneAbbrev r m) _ f) =
      inclOf p (addOneSection d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (eqGtGenPt p (Fbar p) d r m i).comp (inclOf p (addOneAbbrev r m) _) =
      (inclOf p (addOneSection d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, inclOf, inclOf, aeval_X, aeval_X, map_pow,
      ← map_eqGt_toRingHom_genPt_addOne_eq_genPt p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem eqGt_mem_wtLE_addOne (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) (x :
    ℝ)
    (Q : Alg (Fbar p) (addOneAbbrev r m)) (hQ : Q ∈ wtLE p (addOneAbbrev r m) _ τ x) :
    eqGtGenPt p _ d r m i Q ∈ wtLE p (addOneSection d r m) _ (fun y => τ y.1) x := by
  rw [eqGt_eq_rename_oneVariable]
  exact rename_oneVariable_mem_wtLE (ω := fun y : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d => τ y.1) _ hQ

end ExplicitBounds2.NSAevalEqAeval

import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

theorem constantCoeff_map_eq_constantCoeff {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def zeroSucc_posTheoremFactPrime {κ : Type} (m : ℕ) (l : κ) : VarT fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem wdeg_one_imp_single_zeroSucc_pow_eq (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    wdeg p (1 : κ → ℝ) (Finsupp.single (zeroSucc_posTheoremFactPrime m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [wdeg, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [varWt, zeroSucc_posTheoremFactPrime, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem inclOf_eq_gt_add_one_fbar_map (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (ModP.Fbar p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    inclOf p (fun _ : ι × κ => m + 1) (ModP.Fbar p)
            (map ((iterateFrobenius (ModP.Fbar p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => genPt p (fun _ : ι × κ => m + 1) (ModP.Fbar p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ModP.Fbar p)).injective p
  haveI : CharP (Alg (ModP.Fbar p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (Alg (ModP.Fbar p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (inclOf p (fun _ : ι × κ => m + 1) (ModP.Fbar p)).toRingHom.comp
      ((map ((iterateFrobenius (ModP.Fbar p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (Alg (ModP.Fbar p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => genPt p (fun _ : ι × κ => m + 1) (ModP.Fbar p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, constantCoeff_map_eq_constantCoeff, iterateFrobenius_def, inclOf, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, inclOf, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem factPrime133 : FactPrimeCommRingFinImp := by
  intro N q d t u p _ R _ σ B arg47 M M₀ x2 j₁ j₂ x i hk
  let v := zeroSucc_posTheoremFactPrime (mulAddPowMul N q t) (x, i)
  have hsupp : (X v ^ p ^ mulAddPowMul N q t :
      Alg (ModP.Fbar p) fun _ : FinSubOne N q d × Fin d => mulAddPowMul N q t + 1).support =
      {Finsupp.single v (p ^ mulAddPowMul N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have h6 := wdeg_one_imp_single_zeroSucc_pow_eq p (mulAddPowMul N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ mulAddPowMul N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_wtGE_dep_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact h6.ge
  · refine (mem_wtLE_dep_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [h6]
    exact_mod_cast hk
  · rw [inclOf_eq_gt_add_one_fbar_map]
    simp only [AlgHom.toLinearMap_apply, map_pow, eq_one_coeff_one]
    rfl

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq

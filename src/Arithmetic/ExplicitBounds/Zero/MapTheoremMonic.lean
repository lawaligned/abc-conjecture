import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Arithmetic.ExplicitBounds.NSAlgAlgEq.FactPrime

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.NSAlgFinEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.ModP (Fbar)

section Sec49
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_field_eq_field_comp (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (field3 c x) = field3 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [field3]
  · intro i; cases i <;> simp [field3]

theorem field_eq_field_eq (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (field3 c x f) = field3 (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_field_eq_field_comp]; rfl

theorem field_eq_field_comp (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (field8 c x Θ a) = field8 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [field8, Polynomial.hom_eval₂, comp_field_eq_field_comp]

theorem memAeval_comp {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : MemAevalEq I c) : MemAevalEq I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isUnit_comp {Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v) :
    NSAlgAlgEq.IsUnitFieldAnd 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← field_eq_field_eq]; exact h1.map φ, by rw [← field_eq_field_comp, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← field_eq_field_eq, ← field_eq_field_comp, ← map_mul, h3 f]

end Sec49

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem verschiebung_pow_mul_eq_verschiebung_pow_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem frobenius_pow_coeff_zero_eq_coeff_zero [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eq_zero9 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_pow_mul_eq_verschiebung_pow_mul]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, frobenius_pow_coeff_zero_eq_coeff_zero, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem eq102 [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eq_zero9 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem isUnit4 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem ltCoeff {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : NSEq.LtCoeffEq n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem truncate_eq_truncate {n : ℕ} {a b : WittVector p R} (h : NSEq.LtCoeffEq n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def factorsToListDef (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def factorsToGetMul (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorsToListDef q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (factorsToListDef q).get i * Polynomial.C (Ring.inverse ((factorsToListDef q).get i).leadingCoeff)

def prodMemErase (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorsToListDef q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, factorsToGetMul q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem factorsTo_get_dvd (i : Fin (factorsToListDef q).length) : (factorsToListDef q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem irreducible_factorsTo_get (i : Fin (factorsToListDef q).length) :
    Irreducible ((factorsToListDef q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem isUnit_factorsTo_get_leadingCoeff (hq : q.Monic) (i : Fin (factorsToListDef q).length) :
    IsUnit ((factorsToListDef q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := factorsTo_get_dvd i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem isUnit_inverse_factorsTo_get (hq : q.Monic) (i : Fin (factorsToListDef q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((factorsToListDef q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (isUnit_factorsTo_get_leadingCoeff hq i).unit ▸
    (isUnit_factorsTo_get_leadingCoeff hq i).unit⁻¹.isUnit)

theorem factorsTo_monic (hq : q.Monic) (i : Fin (factorsToListDef q).length) :
    (factorsToGetMul q i).Monic := by
  have hu := isUnit_factorsTo_get_leadingCoeff hq i
  unfold factorsToGetMul Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem irreducible_factorsTo (hq : q.Monic) (i : Fin (factorsToListDef q).length) :
    Irreducible (factorsToGetMul q i) :=
  (associated_mul_unit_right ((factorsToListDef q).get i) _ (isUnit_inverse_factorsTo_get hq i)).irreducible_iff.mp
    (irreducible_factorsTo_get i)

theorem prod_factorsTo_eq (hq : q.Monic) : ∏ i, factorsToGetMul q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => factorsTo_monic hq i) hq ?_
  have h1 : Associated (∏ i, factorsToGetMul q i) (∏ i, (factorsToListDef q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnit_inverse_factorsTo_get hq i)
  have h2 : ∏ i, (factorsToListDef q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, factorsToListDef, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem factorsTo_mul_prodMem_eq (hq : q.Monic) (i : Fin (factorsToListDef q).length) :
    factorsToGetMul q i * prodMemErase q i = q := by
  rw [prodMemErase, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_factorsTo_eq hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem aeval_totalDegree_le_totalDegree2 {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem field_eq_gt_imp {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (field3
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : field3 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [field3, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact aeval_totalDegree_le_totalDegree2 _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem optionEquivLeft_fin_symm_totalDegree {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aeval_optionEquivLeft_symm_eq {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducible_map {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have h9 : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have h10 : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ h10
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, h9] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, h9]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section CombFintypeImp
variable (k : Type) [Field k] (s n : ℕ)

abbrev AlgFinEqGtAbbrev : Type := Alg k fun _ : Fin s => n

abbrev FractionRingDefZeroDef : Type := FractionRing (AlgFinEqGtAbbrev k s n)

def zeroDefZero (hn : 0 < n) (l : Fin s) : VarT fun _ : Fin s => n := ⟨(l, 0), hn⟩

def fn146 (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] AlgFinEqGtAbbrev k s n :=
  rename (zeroDefZero s n hn)

def aevalVarTFin : AlgFinEqGtAbbrev k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : VarT (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem aevalVar_comp_toRingHom_eq (hn : 0 < n) :
    (aevalVarTFin k s n).toRingHom.comp (fn146 k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (aevalVarTFin k s n).comp (fn146 k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, fn146, rename_X, aevalVarTFin, aeval_X]
      simp [zeroDefZero]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem injective8 (hn : 0 < n) : Function.Injective (fn146 k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [zeroDefZero] using congrArg (fun v : VarT (fun _ : Fin s => n) => v.1.1) h

def algebraMapCompToRingHom (hn : 0 < n) : MvPolynomial (Fin s) k →+* FractionRingDefZeroDef k s n :=
  (algebraMap (AlgFinEqGtAbbrev k s n) (FractionRingDefZeroDef k s n)).comp (fn146 k s n hn).toRingHom

def factorsToMapTheorem (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (factorsToListDef q).length) : Polynomial (FractionRingDefZeroDef k s n) :=
  (factorsToGetMul q i).map (algebraMapCompToRingHom k s n hn)

theorem irreducible_factorsTo2 {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (factorsToListDef q).length) : Irreducible (factorsToMapTheorem k s n q hn i) := by
  rw [factorsToMapTheorem, algebraMapCompToRingHom, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((factorsTo_monic hq i).map _)).mp
    (irreducible_map _ _ (aevalVar_comp_toRingHom_eq k s n hn) (factorsTo_monic hq i)
      (irreducible_factorsTo hq i))

end CombFintypeImp

section Sec25
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit)
  (c : γ → WittVector p (Fbar p))

def eqGt16 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (Fbar p) :=
  field3 (fun g => C ((c g).coeff 0)) X

def eq46 : MvPolynomial (Fin s) (Fbar p) := eqGt16 (s := s) c 𝓜.dl

def mapTheoremMonic : Polynomial (MvPolynomial (Fin s) (Fbar p)) := 𝓜.W.map (eqGt16 c)

theorem mapTheorem_monic : (mapTheoremMonic 𝓜 c).Monic := 𝓜.monic.1.map _

theorem eq_gt3 {S : Type} [CommRing S] [Algebra (Fbar p) S]
    (ψ : MvPolynomial (Fin s) (Fbar p) →ₐ[Fbar p] S) :
    (ψ : MvPolynomial (Fin s) (Fbar p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (Fbar p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem field_eq_gt_algebraMap {S : Type} [CommRing S] [Algebra (Fbar p) S]
    (ψ : MvPolynomial (Fin s) (Fbar p) →ₐ[Fbar p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    field3 (fun g => algebraMap (Fbar p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (eqGt16 c f) := by
  have h := field_eq_field_eq (ψ : MvPolynomial (Fin s) (Fbar p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [eq_gt3] at h
  rw [eqGt16]
  exact h.symm

theorem field_eq_gt_algebraMap_fbar_coeff_zero {S : Type} [CommRing S] [Algebra (Fbar p) S]
    (ψ : MvPolynomial (Fin s) (Fbar p) →ₐ[Fbar p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    field8 (fun g => algebraMap (Fbar p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (eqGt16 c)).map (ψ : MvPolynomial (Fin s) (Fbar p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, field8, eqGt16, comp_field_eq_field_comp,
      eq_gt3]
  rfl

abbrev mapAlgebraMapFbarTheoremCommRing (S : Type) [CommRing S] [Algebra (Fbar p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (Fbar p) S) (c g)

theorem constantCoeff_comp_mapAlgebra_eq (S : Type) [CommRing S] [Algebra (Fbar p) S] :
    WittVector.constantCoeff ∘ mapAlgebraMapFbarTheoremCommRing c S = fun g => algebraMap (Fbar p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def aevalEqGtCoeffZero {S : Type} [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S) :
    MvPolynomial (Fin s) (Fbar p) →ₐ[Fbar p] S :=
  aeval fun l => (T l).coeff 0

theorem field_coeff_zero_eq {S : Type} [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (field3 (mapAlgebraMapFbarTheoremCommRing c S) T f).coeff 0 = aevalEqGtCoeffZero T (eqGt16 c f) := by
  have h := field_eq_field_eq WittVector.constantCoeff (mapAlgebraMapFbarTheoremCommRing c S) T f
  rw [constantCoeff_comp_mapAlgebra_eq] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => aevalEqGtCoeffZero T (X l) := by
    funext l; simp [aevalEqGtCoeffZero]
  rw [← WittVector.constantCoeff_apply, h, hx, field_eq_gt_algebraMap]

theorem field_mapAlgebra_coeff_zero {S : Type} [CommRing S] [Algebra (Fbar p) S]
    (T : WittPt p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (field8 (mapAlgebraMapFbarTheoremCommRing c S) T θ a).coeff 0 =
      ((a.map (eqGt16 c)).map (aevalEqGtCoeffZero T : MvPolynomial (Fin s) (Fbar p) →+* S)).eval
        (θ.coeff 0) := by
  have h := field_eq_field_comp WittVector.constantCoeff (mapAlgebraMapFbarTheoremCommRing c S) T θ a
  rw [constantCoeff_comp_mapAlgebra_eq] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => aevalEqGtCoeffZero T (X l) := by
    funext l; simp [aevalEqGtCoeffZero]
  rw [← WittVector.constantCoeff_apply, h, hx, field_eq_gt_algebraMap_fbar_coeff_zero, WittVector.constantCoeff_apply]

variable {c}

theorem coeff_zero_eq_and {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) {F : Type} [Field F] [Algebra (Fbar p) F] (T : WittPt p (Fin s) F) (r :
        F)
    (hd : aevalEqGtCoeffZero T (eq46 𝓜 c) ≠ 0)
    (hr : ((mapTheoremMonic 𝓜 c).map (aevalEqGtCoeffZero T : MvPolynomial (Fin s) (Fbar p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : WittPt p Φ F), Θ.coeff 0 = r ∧ Struct2 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (Fbar p) F).injective p
  have h6 : MemAevalEq I (fun g => algebraMap (Fbar p) F ((c g).coeff 0)) :=
    memAeval_comp ((algebraMap (Fbar p) F).comp WittVector.constantCoeff) hc
  have h9 : IsUnit (field3 (fun g => algebraMap (Fbar p) F ((c g).coeff 0))
      (fun l => aevalEqGtCoeffZero T (X l)) 𝓜.dl) := by
    rw [field_eq_gt_algebraMap]; exact hd.isUnit
  have f3 : field8
      (fun g => algebraMap (Fbar p) F ((c g).coeff 0)) (fun l => aevalEqGtCoeffZero T (X l)) r
      𝓜.W = 0 := by
    rw [field_eq_gt_algebraMap_fbar_coeff_zero]; exact hr
  have h8 := (hM F _ _ r (fun f => ↑h9.unit⁻¹ * field8 (fun g => algebraMap (Fbar p) F
    ((c g).coeff 0)) (fun l => aevalEqGtCoeffZero T (X l)) r (𝓜.el f)) h6 h9 f3
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [field_eq_gt_algebraMap_fbar_coeff_zero] at h8
  obtain ⟨Θ, hΘ, x2⟩ := NSAlgAlgEq.factPrime81 p F 1 (𝓜.W.map (field3
      (mapAlgebraMapFbarTheoremCommRing c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (field8 (mapAlgebraMapFbarTheoremCommRing c F) T _ 𝓜.W).coeff 0 = 0
      rw [field_mapAlgebra_coeff_zero, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((field8 (mapAlgebraMapFbarTheoremCommRing c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [field_mapAlgebra_coeff_zero, WittVector.teichmuller_coeff_zero]
      exact h8)
  have hdl : IsUnit (field3 (mapAlgebraMapFbarTheoremCommRing c F) T 𝓜.dl) :=
    isUnit4 (by rw [field_coeff_zero_eq]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * field8 (mapAlgebraMapFbarTheoremCommRing c F) T Θ (𝓜.el f),
    (x2 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def eqGtLtCoeffZero {F : Type} [CommRing F] (n : ℕ) (T : WittPt p (Fin s) F) : WittPt p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem aux448 {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (Fbar p) F]
    {T : WittPt p (Fin s) F} {Θ : WittVector p F} {v : WittPt p Φ F} (h : Struct2 𝓜 p c T Θ v) :
    ∃ (field60 : WittVector p F) (v' : WittPt p Φ F), Struct2 𝓜 p c (eqGtLtCoeffZero n T) field60 v' ∧
      field60.coeff 0 = Θ.coeff 0 ∧ ∀ f, NSEq.LtCoeffEq n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (Fbar p) F).injective p
  obtain ⟨hdl, hW, h9⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ eqGtLtCoeffZero n T = tr ∘ T := funext fun l =>
    truncate_eq_truncate fun j hj => by simp [eqGtLtCoeffZero, hj]
  have h6 : MemAevalEq I (mapAlgebraMapFbarTheoremCommRing c F) :=
    memAeval_comp (WittVector.map (algebraMap (Fbar p) F)) hc
  have h10 : ∀ θ a, tr (field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) θ a) =
      tr (field8 (mapAlgebraMapFbarTheoremCommRing c F) T θ a) := fun θ a => by
    rw [field_eq_field_comp, field_eq_field_comp, hT]
  have hat : ∀ f, tr (field3 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) f) =
      tr (field3 (mapAlgebraMapFbarTheoremCommRing c F) T f) := fun f => by
    rw [field_eq_field_eq, field_eq_field_eq, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    ltCoeff h 0 hn
  have h8 := (hM _ (mapAlgebraMapFbarTheoremCommRing c F) T Θ v h6 hdl hW h9).1
  obtain ⟨field60, h11, x2⟩ := NSAlgAlgEq.factPrime81 p F n
    (𝓜.W.map (field3 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply ltCoeff
      change tr (field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) Θ 𝓜.W) = tr 0
      rw [h10, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (h10 Θ _)]
      exact h8.map WittVector.constantCoeff)
  have h14 : IsUnit (field3 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) 𝓜.dl) :=
    isUnit4 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have h15 : tr field60 = tr Θ := truncate_eq_truncate x2
  refine ⟨field60,
      fun f => ↑h14.unit⁻¹ * field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) field60 (𝓜.el f),
    ⟨h14, by rw [Polynomial.eval_map] at h11; exact h11,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, x2 0 hn, fun f => ?_⟩
  apply ltCoeff
  apply (hdl.map tr).mul_left_cancel
  have e1 : field3 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) 𝓜.dl * (↑h14.unit⁻¹ *
      field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) field60 (𝓜.el f)) =
        field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) field60 (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) field60 (𝓜.el f)) =
      tr (field8 (mapAlgebraMapFbarTheoremCommRing c F) T Θ (𝓜.el f)) := by
    rw [field_eq_field_comp, field_eq_field_comp, hT, h15]
  calc tr (field3 (mapAlgebraMapFbarTheoremCommRing c F) T 𝓜.dl) * tr (↑h14.unit⁻¹ *
        field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) field60 (𝓜.el f)) =
        tr (field3 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) 𝓜.dl * (↑h14.unit⁻¹ *
          field8 (mapAlgebraMapFbarTheoremCommRing c F) (eqGtLtCoeffZero n T) field60 (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (field8 (mapAlgebraMapFbarTheoremCommRing c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (field3 (mapAlgebraMapFbarTheoremCommRing c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, h9 f]

end Sec25

end ExplicitBounds2.NS393.Zero4.NSAlgFinEq

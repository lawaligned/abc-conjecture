import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.NSAlgAlgEq.FactPrime

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.ModP (Fbar)

section Sec49
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem comp_field_eq_field_comp (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (field3 c x) = field3 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [field3]
  · intro i; cases i <;> simp [field3]

private theorem field_eq_field_eq (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (field3 c x f) = field3 (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_field_eq_field_comp]; rfl

private theorem field_eq_field_comp (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (field8 c x Θ a) = field8 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [field8, Polynomial.hom_eval₂, comp_field_eq_field_comp]

private theorem memAeval_comp {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : MemAevalEq I c) : MemAevalEq I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem isUnit_comp {Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (φ : S →+* S')
    {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v) :
    NSAlgAlgEq.IsUnitFieldAnd 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← field_eq_field_eq]; exact h1.map φ, by rw [← field_eq_field_comp, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← field_eq_field_eq, ← field_eq_field_comp, ← map_mul, h3 f]

end Sec49

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem verschiebung_pow_mul_eq_verschiebung_pow_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem frobenius_pow_coeff_zero_eq_coeff_zero [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem eq_zero9 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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

private theorem eq102 [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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

private theorem isUnit4 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem charP2 {A : Type} [CommRing A] [Nontrivial A] (f : Fbar p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section NSFieldAlgebraMv
variable {C : Type} [CommRing C] (g : Polynomial C)

private def liftCompAlgebraMap : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem liftComp_eq_algebraMap_fractionRing (a : C) :
    liftCompAlgebraMap g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem injective_liftComp (hg : g.Monic) : Function.Injective (liftCompAlgebraMap g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : liftCompAlgebraMap g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [liftCompAlgebraMap, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem isReduced_adjoinRoot {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end NSFieldAlgebraMv

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (c : γ → WittVector p (Fbar p))

private abbrev Pred68 (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (Fbar p)

private def coeffZeroDefFactPrime : γ → Pred68 p s η := fun g => C ((c g).coeff 0)

private def zeroDefEqField (p s : ℕ) [Fact p.Prime] : Fin s → Pred68 p s η :=
  fun i => X (Sum.inl i, 0)

private def eq46 : Pred68 p s η :=
  field3 (coeffZeroDefFactPrime η (s := s) c) (zeroDefEqField η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev AwayDefMapAlgebraPolynomialEq : Type := Localization.Away (eq46 η 𝓜 c)

private def mapAlgebraMap : Polynomial (AwayDefMapAlgebraPolynomialEq η 𝓜 c) :=
  𝓜.W.map ((algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c)).comp
    (field3 (coeffZeroDefFactPrime η c) (zeroDefEqField η p s)))

private abbrev AdjoinRootMapAlgebraDefCompAlgebraPred : Type := AdjoinRoot (mapAlgebraMap η 𝓜 c)

private def compAlgebraMapDefMapDefImp : Pred68 p s η →+* AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c :=
  (AdjoinRoot.of (mapAlgebraMap η 𝓜 c)).comp (algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c))

private def mapDefFin : γ → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) :=
  fun g => WittVector.map ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) (c g)

private def eqGtTheorem2 : Fin s → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) :=
  fun i => WittVector.mk p fun j => compAlgebraMapDefMapDefImp η 𝓜 c (X (Sum.inl i, j))

private theorem mapAlgebra_eval₂_eq_field_comp_algebraMap_pred {S : Type} [CommRing S] (μ : AwayDefMapAlgebraPolynomialEq η 𝓜 c →+* S) (x : S) :
    (mapAlgebraMap η 𝓜 c).eval₂ μ x =
      field8 ((μ.comp (algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c))) ∘ coeffZeroDefFactPrime η c)
        ((μ.comp (algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c))) ∘ zeroDefEqField η p s) x 𝓜.W := by
  unfold mapAlgebraMap field8
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_field_eq_field_comp]

private theorem field_compAlgebra_comp_coeffZero_compAlgebra :
    field8 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s)
      (AdjoinRoot.root (mapAlgebraMap η 𝓜 c)) 𝓜.W = 0 := by
  have := mapAlgebra_eval₂_eq_field_comp_algebraMap_pred η 𝓜 c (AdjoinRoot.of (mapAlgebraMap η 𝓜 c))
    (AdjoinRoot.root (mapAlgebraMap η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem isUnit_compAlgebra : IsUnit (compAlgebraMapDefMapDefImp η 𝓜 c (eq46 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (eq46 η 𝓜 c)).map (AdjoinRoot.of _)

private theorem isUnit_compAlgebra_field_coeffZero :
    IsUnit (compAlgebraMapDefMapDefImp η 𝓜 c (field3 (coeffZeroDefFactPrime η (s := s) c) (zeroDefEqField η p s) 𝓜.dl)) := by
  have h : IsUnit (compAlgebraMapDefMapDefImp η 𝓜 c (field3 (coeffZeroDefFactPrime η (s := s) c) (zeroDefEqField η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnit_compAlgebra η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem isUnit_compAlgebra_inr_zero (j : η) : IsUnit (compAlgebraMapDefMapDefImp η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (compAlgebraMapDefMapDefImp η 𝓜 c (field3 (coeffZeroDefFactPrime η (s := s) c) (zeroDefEqField η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnit_compAlgebra η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem memAeval_compAlgebra_comp_coeffZero {I : Ideal (MvPolynomial γ ℤ)} (hc : MemAevalEq I c) :
    MemAevalEq I (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η (s := s) c) :=
  memAeval_comp ((compAlgebraMapDefMapDefImp η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem isUnit_field_compAlgebra_comp_coeffZero {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) :
    IsUnit (field8 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s)
      (AdjoinRoot.root (mapAlgebraMap η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (field3 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s)
          𝓜.dl) := by
    rw [← field_eq_field_eq]; exact isUnit_compAlgebra_field_coeffZero η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * field8 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c)
    (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s) (AdjoinRoot.root _) (𝓜.el f)) (memAeval_compAlgebra_comp_coeffZero η 𝓜 c hc) hd
    (field_compAlgebra_comp_coeffZero_compAlgebra η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem mapAlgebra_separable {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) : (mapAlgebraMap η 𝓜 c).Separable := by
  have h := isUnit_field_compAlgebra_comp_coeffZero η 𝓜 c hM hc
  have e : field8 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s)
      (AdjoinRoot.root (mapAlgebraMap η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (mapAlgebraMap η 𝓜 c)) := by
    have hd : Polynomial.derivative (mapAlgebraMap η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c)).comp
          (field3 (coeffZeroDefFactPrime η c) (zeroDefEqField η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_field_eq_field_comp]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (mapAlgebraMap η 𝓜 c))
  have h1 : AdjoinRoot.mk (mapAlgebraMap η 𝓜 c) (Polynomial.derivative (mapAlgebraMap η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem constantCoeff_comp_mapDef_eq_compAlgebra_comp :
    WittVector.constantCoeff ∘ mapDefFin η 𝓜 c = compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c := by
  funext g; simp [mapDefFin, coeffZeroDefFactPrime, WittVector.map_coeff]

private theorem constantCoeff_comp_eqGt_eq_compAlgebra_comp :
    WittVector.constantCoeff ∘ eqGtTheorem2 η 𝓜 c = compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s := by
  funext i; simp [eqGtTheorem2, zeroDefEqField]

private theorem coeff_zero_eq_root_mapAlgebra_and_isUnit {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) [Nontrivial (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)) (v : Φ → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (mapAlgebraMap η 𝓜 c) ∧
      NSAlgAlgEq.IsUnitFieldAnd 𝓜 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) Θ v := by
  have : CharP (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) p := charP2 ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C)
  have h6 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)),
      (field8 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) θ a).coeff 0 =
        field8 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s) (θ.coeff
            0) a := by
    intro a θ
    have := field_eq_field_comp WittVector.constantCoeff (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) θ a
    rw [constantCoeff_comp_mapDef_eq_compAlgebra_comp, constantCoeff_comp_eqGt_eq_compAlgebra_comp] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (field3 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) f).coeff 0 =
        field3 (compAlgebraMapDefMapDefImp η 𝓜 c ∘ coeffZeroDefFactPrime η c) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ zeroDefEqField η p s) f := by
    intro f
    have := field_eq_field_eq WittVector.constantCoeff (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) f
    rw [constantCoeff_comp_mapDef_eq_compAlgebra_comp, constantCoeff_comp_eqGt_eq_compAlgebra_comp] at this
    exact this
  obtain ⟨Θ, hΘ, x2⟩ := NSAlgAlgEq.factPrime81 p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) 1
    (𝓜.W.map (field3 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (mapAlgebraMap η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := h6 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (mapAlgebraMap η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, field_compAlgebra_comp_coeffZero_compAlgebra] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := h6 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (mapAlgebraMap η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnit_field_compAlgebra_comp_coeffZero η 𝓜 c hM hc))
  have hdl : IsUnit (field3 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) 𝓜.dl) := by
    apply isUnit4
    rw [hat, ← field_eq_field_eq]
    exact isUnit_compAlgebra_field_coeffZero η 𝓜 c
  refine ⟨Θ,
      fun f => ↑hdl.unit⁻¹ * field8 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) Θ (𝓜.el f),
    (x2 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem wittVector_adjoinRoot_wittVector_adjoinRoot [Nontrivial (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)] :
    ∃ u : η → (WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)).coeff k = compAlgebraMapDefMapDefImp η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) p := charP2 ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C)
  refine ⟨fun j => (isUnit4
    (x := WittVector.mk p fun k => compAlgebraMapDefMapDefImp η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact isUnit_compAlgebra_inr_zero η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem fbar_eq_gt_map {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (Fbar p) S'] {dep : ι → ℕ}
    (f : Fbar p →+* S) (φ : S →+* S') (hf : algebraMap (Fbar p) S' = φ.comp f) (z : WittPt p ι S)
    (Q : Alg (Fbar p) dep) :
    ev (Fbar p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem eq_gt_map_elim {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : WittPt p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section Pred5
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (c : γ → WittVector p (Fbar p))

private theorem injective_comp_compAlgebra_and {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) {z : AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c →+* F),
      Function.Injective (ψ.comp (compAlgebraMapDefMapDefImp η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : eq46 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (AwayDefMapAlgebraPolynomialEq η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (eq46 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h9 : (1 : AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (mapAlgebraMap η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (mapAlgebraMap η 𝓜 c)), Subsingleton.elim (1 : AwayDefMapAlgebraPolynomialEq η 𝓜 c) 0]
    rw [← mul_one z, h9, mul_zero]
  have : IsDomain (AwayDefMapAlgebraPolynomialEq η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := injective_liftComp (mapAlgebraMap η 𝓜 c) (𝓜.monic.1.map _)
  have h10 := isReduced_adjoinRoot
    (h := (mapAlgebraMap η 𝓜 c).map (algebraMap _ (FractionRing (AwayDefMapAlgebraPolynomialEq η 𝓜 c))))
    (mapAlgebra_separable η 𝓜 c hM hc).map
  have hz' : liftCompAlgebraMap (mapAlgebraMap η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, x3⟩ : ∃ Q : Ideal (AdjoinRoot ((mapAlgebraMap η 𝓜 c).map
      (algebraMap _ (FractionRing (AwayDefMapAlgebraPolynomialEq η 𝓜 c))))), Q.IsPrime ∧
        liftCompAlgebraMap (mapAlgebraMap η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : liftCompAlgebraMap (mapAlgebraMap η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (h10.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((mapAlgebraMap η 𝓜 c).map (algebraMap _ (FractionRing (AwayDefMapAlgebraPolynomialEq η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (liftCompAlgebraMap (mapAlgebraMap η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (liftCompAlgebraMap (mapAlgebraMap η 𝓜 c))).comp (compAlgebraMapDefMapDefImp η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (AwayDefMapAlgebraPolynomialEq η 𝓜 c) (FractionRing (AwayDefMapAlgebraPolynomialEq η 𝓜 c))
          (algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c) a)) := fun a => by
      simp only [compAlgebraMapDefMapDefImp, RingHom.comp_apply]
      exact congrArg κ (liftComp_eq_algebraMap_fractionRing _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (eq46 η 𝓜 c)) (AwayDefMapAlgebraPolynomialEq η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (AwayDefMapAlgebraPolynomialEq η 𝓜 c) (FractionRing (AwayDefMapAlgebraPolynomialEq η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply x3
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem eval₂_compAlgebra_comp_eq {n : ℕ} (P : NSEq.AlgEqGt (Fbar p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (Fbar p) Ω] T Θ (v : WittPt p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), Struct2 𝓜 p c T Θ v →
      Function.Injective (ev (Fbar p) (fun _ : Fin s => n) T) →
      ev (Fbar p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {w1 : WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)} {zeroSucc_posVariableDefAlg : Φ → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c)}
    (hU : NSAlgAlgEq.IsUnitFieldAnd 𝓜 (mapDefFin η 𝓜 c) (eqGtTheorem2 η 𝓜 c) w1 zeroSucc_posVariableDefAlg)
    (f3 : η → (WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (compAlgebraMapDefMapDefImp η 𝓜 c))) :
    ψ (eval₂ ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) (fun w => (Sum.elim zeroSucc_posVariableDefAlg (Sum.elim
      (fun j => (f3 j : WittVector p _)) fun j => ((f3 j)⁻¹ : (WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (Fbar p) F := (ψ.comp ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C)).toAlgebra
  let emb : VarT (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have h9 : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have h10 : ∀ Q' : NSEq.AlgEqGt (Fbar p) n (Fin s),
      ev (Fbar p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (eqGtTheorem2 η 𝓜 c i)) Q' =
        ψ (compAlgebraMapDefMapDefImp η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [fbar_eq_gt_map ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) (fun w => (eqGtTheorem2 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) ((compAlgebraMapDefMapDefImp η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) (compAlgebraMapDefMapDefImp η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = compAlgebraMapDefMapDefImp η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = compAlgebraMapDefMapDefImp η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (Fbar p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (eqGtTheorem2 η 𝓜 c i))) := by
    intro a b h
    rw [h10, h10] at h
    exact rename_injective emb h9 (hψ h)
  have h8 := isUnit_comp 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ mapDefFin η 𝓜 c =
      fun g => WittVector.map (algebraMap (Fbar p) F) (c g) := by
    funext g; ext j; simp [mapDefFin, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at h8
  have h0 := hgen F (fun i => WittVector.map ψ (eqGtTheorem2 η 𝓜 c i)) (WittVector.map ψ w1)
    (fun f => WittVector.map ψ (zeroSucc_posVariableDefAlg f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (f3 j)) h8 hinj
  rw [← eq_gt_map_elim, fbar_eq_gt_map ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end Pred5

theorem fintypeMv : FintypeMvPolynomialUnitCommRingImp := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u h8
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP2 (algebraMap (Fbar p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (Fbar p) S) (c g)
  have i1 : NSAlgAlgEq.IsUnitFieldAnd 𝓜 cS T Θ v := h8
  let β₀ : Pred68 p s η →+* S := eval₂Hom (algebraMap (Fbar p) S) fun h9 =>
    (Sum.elim T (fun j => (u j : WittVector p S)) h9.1).coeff h9.2
  have h10 : β₀ ∘ coeffZeroDefFactPrime η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffZeroDefFactPrime, cS, WittVector.map_coeff]
  have h11 : β₀ ∘ zeroDefEqField η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, zeroDefEqField]
  have h14 : IsUnit (β₀ (eq46 η 𝓜 c)) := by
    change IsUnit (β₀ (field3 (coeffZeroDefFactPrime η (s := s) c) (zeroDefEqField η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, field_eq_field_eq, h10, h11, ← field_eq_field_eq, map_prod]
    refine (i1.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : AwayDefMapAlgebraPolynomialEq η 𝓜 c →+* S := IsLocalization.Away.lift (eq46 η 𝓜 c) h14
  have hμ : μ.comp (algebraMap (Pred68 p s η) (AwayDefMapAlgebraPolynomialEq η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h14
  have h6 : (mapAlgebraMap η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [mapAlgebra_eval₂_eq_field_comp_algebraMap_pred, hμ, h10, h11]
    have := field_eq_field_comp WittVector.constantCoeff cS T Θ 𝓜.W
    rw [i1.2.1, map_zero] at this
    exact this.symm
  let φ : AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) h6
  have hφ : ∀ a, φ (compAlgebraMapDefMapDefImp η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, compAlgebraMapDefMapDefImp, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨w1, zeroSucc_posVariableDefAlg, x2, hU⟩ := coeff_zero_eq_root_mapAlgebra_and_isUnit η 𝓜 c hM hc
  obtain ⟨f3, h15⟩ := wittVector_adjoinRoot_wittVector_adjoinRoot η 𝓜 c
  have hP : WittVector.map φ ∘ mapDefFin η 𝓜 c = cS := by
    funext g; ext j; simp [mapDefFin, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ eqGtTheorem2 η 𝓜 c = T := by
    funext i; ext j; simp [eqGtTheorem2, WittVector.map_coeff, hφ, β₀]
  have hS' := isUnit_comp 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ w1 = Θ := by
    refine eq102 (𝓜.W.map (field3 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact i1.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, x2, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have m2 : MemAevalEq I cS := memAeval_comp (WittVector.map (algebraMap (Fbar p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v m2 i1.1 i1.2.1 i1.2.2).1).map
        WittVector.constantCoeff
  have fn94 : (fun f => WittVector.map φ (zeroSucc_posVariableDefAlg f)) = v := by
    funext f
    apply i1.1.mul_left_cancel
    rw [i1.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (f3 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, h15, hφ, β₀]
  have hf : algebraMap (Fbar p) S = φ.comp ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : WittPt p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim zeroSucc_posVariableDefAlg (Sum.elim (fun j => (f3 j : WittVector p _))
        fun j => ((f3 j)⁻¹ : (WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred η 𝓜 c))ˣ)) l) := by
    rw [eq_gt_map_elim, fn94]
    simp only [hu]
  rw [e, fbar_eq_gt_map ((compAlgebraMapDefMapDefImp η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, h16⟩ := injective_comp_compAlgebra_and η 𝓜 c hM hc hz
  exact h16 (eval₂_compAlgebra_comp_eq η 𝓜 c P hgen hU f3 ψ hψ)

end ExplicitBounds2.NS393.Zero4

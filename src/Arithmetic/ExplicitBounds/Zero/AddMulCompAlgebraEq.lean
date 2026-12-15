import Arithmetic.ExplicitBounds.Zero.LtCoeffField
import Arithmetic.ExplicitBounds.NSAlgAlgEq.FactPrime

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.PredImpLeImpImpFintypeMv
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.ModP (Fbar)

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

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)
  (c : γ → WittVector p (Fbar p))

abbrev Pred68 (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (Fbar p)

def coeffZeroDefFactPrime : γ → Pred68 p s := fun g => C ((c g).coeff 0)

def zeroDefEqField (p s : ℕ) [Fact p.Prime] : Fin s → Pred68 p s := fun i => X (i, 0)

def eq46 : Pred68 p s := field3 (coeffZeroDefFactPrime (s := s) c) (zeroDefEqField p s) 𝓜.dl

abbrev AwayDefMapAlgebraPolynomialEq : Type := Localization.Away (eq46 𝓜 c)

def mapAlgebraMap : Polynomial (AwayDefMapAlgebraPolynomialEq 𝓜 c) :=
  𝓜.W.map ((algebraMap (Pred68 p s) (AwayDefMapAlgebraPolynomialEq 𝓜 c)).comp (field3 (coeffZeroDefFactPrime c)
      (zeroDefEqField p s)))

abbrev AdjoinRootMapAlgebraDefCompAlgebraPred : Type := AdjoinRoot (mapAlgebraMap 𝓜 c)

def compAlgebraMapDefMapDefImp : Pred68 p s →+* AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c :=
  (AdjoinRoot.of (mapAlgebraMap 𝓜 c)).comp (algebraMap (Pred68 p s) (AwayDefMapAlgebraPolynomialEq 𝓜 c))

def mapDefFin : γ → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) :=
  fun g => WittVector.map (algebraMap (Fbar p) (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)) (c g)

def eqGtTheorem2 : Fin s → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) :=
  fun i => WittVector.mk p fun j => compAlgebraMapDefMapDefImp 𝓜 c (X (i, j))

theorem compAlgebra_eq_algebraMap_fbar (k : Fbar p) : compAlgebraMapDefMapDefImp 𝓜 c (C k) = algebraMap (Fbar p) (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) k := rfl

theorem mapAlgebra_eval₂_eq_field_comp_algebraMap_pred {S : Type} [CommRing S] (μ : AwayDefMapAlgebraPolynomialEq 𝓜 c →+* S) (x : S) :
    (mapAlgebraMap 𝓜 c).eval₂ μ x =
      field8 ((μ.comp (algebraMap (Pred68 p s) (AwayDefMapAlgebraPolynomialEq 𝓜 c))) ∘ coeffZeroDefFactPrime c)
        ((μ.comp (algebraMap (Pred68 p s) (AwayDefMapAlgebraPolynomialEq 𝓜 c))) ∘ zeroDefEqField p s) x 𝓜.W := by
  unfold mapAlgebraMap field8
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_field_eq_field_comp]

theorem field_compAlgebra_comp_coeffZero_compAlgebra :
    field8 (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c) (compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s)
      (AdjoinRoot.root (mapAlgebraMap 𝓜 c)) 𝓜.W = 0 := by
  have := mapAlgebra_eval₂_eq_field_comp_algebraMap_pred 𝓜 c (AdjoinRoot.of (mapAlgebraMap 𝓜 c))
    (AdjoinRoot.root (mapAlgebraMap 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem isUnit_compAlgebra : IsUnit (compAlgebraMapDefMapDefImp 𝓜 c (eq46 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (eq46 𝓜 c)).map (AdjoinRoot.of _)

theorem memAeval_compAlgebra_comp_coeffZero {I : Ideal (MvPolynomial γ ℤ)} (hc : MemAevalEq I c) :
    MemAevalEq I (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c) :=
  memAeval_comp ((compAlgebraMapDefMapDefImp 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem isUnit_field_compAlgebra_comp_coeffZero {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) :
    IsUnit (field8 (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c) (compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s)
      (AdjoinRoot.root (mapAlgebraMap 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (field3 (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c) (compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s) 𝓜.dl) :=
      by
    rw [← field_eq_field_eq]; exact isUnit_compAlgebra 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * field8 (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c)
    (compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s) (AdjoinRoot.root _) (𝓜.el f)) (memAeval_compAlgebra_comp_coeffZero 𝓜 c hc) hd
    (field_compAlgebra_comp_coeffZero_compAlgebra 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem charP2 {A : Type} [CommRing A] [Nontrivial A] (f : Fbar p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem constantCoeff_comp_mapDef_eq_compAlgebra_comp :
    WittVector.constantCoeff ∘ mapDefFin 𝓜 c = compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c := by
  funext g; simp [mapDefFin, coeffZeroDefFactPrime, WittVector.map_coeff, compAlgebra_eq_algebraMap_fbar]

theorem constantCoeff_comp_eqGt_eq_compAlgebra_comp :
    WittVector.constantCoeff ∘ eqGtTheorem2 𝓜 c = compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s := by
  funext i; simp [eqGtTheorem2, zeroDefEqField]

theorem coeff_zero_eq_root_mapAlgebra_and_isUnit {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I)
    (hc : MemAevalEq I c) [Nontrivial (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)) (v : Φ → WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (mapAlgebraMap 𝓜 c) ∧
      NSAlgAlgEq.IsUnitFieldAnd 𝓜 (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) Θ v := by
  have : CharP (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) p := charP2 ((compAlgebraMapDefMapDefImp 𝓜 c).comp C)
  have h6 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)),
      (field8 (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) θ a).coeff 0 =
        field8 (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c) (compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s) (θ.coeff 0) a :=
            by
    intro a θ
    have := field_eq_field_comp WittVector.constantCoeff (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) θ a
    rw [constantCoeff_comp_mapDef_eq_compAlgebra_comp, constantCoeff_comp_eqGt_eq_compAlgebra_comp] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (field3 (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) f).coeff 0 =
        field3 (compAlgebraMapDefMapDefImp 𝓜 c ∘ coeffZeroDefFactPrime c) (compAlgebraMapDefMapDefImp 𝓜 c ∘ zeroDefEqField p s) f := by
    intro f
    have := field_eq_field_eq WittVector.constantCoeff (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) f
    rw [constantCoeff_comp_mapDef_eq_compAlgebra_comp, constantCoeff_comp_eqGt_eq_compAlgebra_comp] at this
    exact this
  obtain ⟨Θ, hΘ, x2⟩ := NSAlgAlgEq.factPrime81 p (AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) 1
    (𝓜.W.map (field3 (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (mapAlgebraMap 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := h6 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (mapAlgebraMap 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, field_compAlgebra_comp_coeffZero_compAlgebra] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := h6 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (mapAlgebraMap 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnit_field_compAlgebra_comp_coeffZero 𝓜 c hM hc))
  have hdl : IsUnit (field3 (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) 𝓜.dl) := by
    apply isUnit4
    rw [hat, ← field_eq_field_eq]
    exact isUnit_compAlgebra 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * field8 (mapDefFin 𝓜 c) (eqGtTheorem2 𝓜 c) Θ (𝓜.el f),
    (x2 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem add_mul_compAlgebra_eq {S : Type} [CommRing S] [Algebra (Fbar p) S]
    {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (i1 : NSAlgAlgEq.IsUnitFieldAnd 𝓜
        (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T Θ v) :
    ∃ φ : AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c →+* S,
      (∀ q, φ (compAlgebraMapDefMapDefImp 𝓜 c q) = eval₂ (algebraMap (Fbar p) S) (fun h8 => (T h8.1).coeff h8.2) q) ∧
        φ (AdjoinRoot.root (mapAlgebraMap 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (Fbar p) S) (c g)
  let β₀ : Pred68 p s →+* S := eval₂Hom (algebraMap (Fbar p) S) fun h8 => (T h8.1).coeff h8.2
  have h9 : β₀ ∘ coeffZeroDefFactPrime c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffZeroDefFactPrime, cS, WittVector.map_coeff]
  have h10 : β₀ ∘ zeroDefEqField p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, zeroDefEqField]
  have h11 : IsUnit (β₀ (eq46 𝓜 c)) := by
    rw [eq46, field_eq_field_eq, h9, h10, ← field_eq_field_eq]
    exact i1.1.map _
  let μ : AwayDefMapAlgebraPolynomialEq 𝓜 c →+* S := IsLocalization.Away.lift (eq46 𝓜 c) h11
  have hμ : μ.comp (algebraMap (Pred68 p s) (AwayDefMapAlgebraPolynomialEq 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h11
  have h6 : (mapAlgebraMap 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [mapAlgebra_eval₂_eq_field_comp_algebraMap_pred, hμ, h9, h10]
    have := field_eq_field_comp WittVector.constantCoeff cS T Θ 𝓜.W
    rw [i1.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) h6, fun q => ?_, AdjoinRoot.lift_root h6⟩
  simp only [compAlgebraMapDefMapDefImp, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem map_eq3 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (Fbar p) S] [CommRing S']
    [Algebra (Fbar p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (Fbar p) S k) = algebraMap (Fbar p) S' k) (z : WittPt p ι S)
    (Q : Alg (Fbar p) dep) :
    ev (Fbar p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (Fbar p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end ExplicitBounds2.NS393.Zero4.PredImpLeImpImpFintypeMv

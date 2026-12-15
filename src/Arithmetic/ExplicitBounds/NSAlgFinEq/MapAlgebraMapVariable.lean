import Arithmetic.ExplicitBounds.NSAlgEqGt.EqCarrierEqOneEqSimpa
import Arithmetic.ExplicitBounds.NSAlgAlgEq.IsUnitFieldAnd

noncomputable section
namespace ExplicitBounds2.NS393.NS23
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

namespace NSAlgFinEq2
open NSAlgEqGt

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)

theorem isUnit6 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v) :
    NSAlgAlgEq.IsUnitFieldAnd 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, field3
      (fun g => f (c g)) (fun i => f (T i)) P = f (field3 c T P) := fun P => by
    rw [field3, field3, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, field8
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (field8 c T Θ a) :=
      fun a => by
    rw [field8, field8, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem memAeval_eq_gt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : MemAevalEq I c) : MemAevalEq I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem genPt_eq_map_algebraMap {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : Alg K dep) :
    ev K dep (genPt p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (genPt p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [eq_one_coeff_one, NSEq13.genPt_one_coeff_one_eq (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem map_ringHom_eq {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittPt p ι S)
    (Q : Alg K dep) : ev K dep (WittPt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (eq_map_ringHom (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def spanEqGt : Ideal (Alg S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ wdeg p 1 J})

abbrev AlgFinEqGtSpanEq : Type := Alg S (fun _ : Fin s => n) ⧸ spanEqGt p S s n t

def mapGenPtDef : WittPt p (Fin s) (AlgFinEqGtSpanEq p S s n t) := WittPt.map (Ideal.Quotient.mk _) (genPt p _ S)

def mapAlgebraMapVariable : WittVector p S →+* WittVector p (AlgFinEqGtSpanEq p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mapGen_eq_map_algebraMap {K : Type} [CommRing K] [Algebra K S] (Q : Alg K fun _ : Fin s => n) :
    ev K _ (mapGenPtDef p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← genPt_eq_map_algebraMap p]
  exact (eq_map_ringHom (Ideal.Quotient.mkₐ K (spanEqGt p S s n t)) (genPt p _ S) Q).symm

omit [Fact p.Prime] in
theorem spanEq_eq_algebraMap_algFin (x : S) : Ideal.Quotient.mk (spanEqGt p S s n t) (C x) =
    algebraMap S (AlgFinEqGtSpanEq p S s n t) x := rfl

theorem coeff_eq_coeff4 {P P' : Alg S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (spanEqGt p S s n t) P = Ideal.Quotient.mk _ P')
    {J : Mon fun _ : Fin s => n}
    (tendstoAtTop : wdeg p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, spanEqGt, mem_ideal_span_monomial_image] at h
  by_contra h6
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 h6)
  have : wdeg p 1 J' ≤ wdeg p 1 J := by
    rw [← add_tsub_cancel_of_le hle, wdeg_add_eq_wdeg_add_wdeg]
    exact le_add_of_nonneg_right (zero_le36 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ wdeg p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : NSDominates.Fin3 Φ B s)

def oneAddMap {A : Type} [CommRing A] [Algebra K A]
    (ρ : WittPt p Φ (Alg (Alg K fun _ : Φ => n) fun _ : Fin s => n))
    (w : WittPt p Φ A) (ε : WittPt p (Fin s) A) : WittPt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : VarT (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end NSAlgFinEq2

end ExplicitBounds2.NS393.NS23

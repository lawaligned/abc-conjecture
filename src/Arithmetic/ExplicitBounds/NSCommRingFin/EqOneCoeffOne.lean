import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffMem

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_truncate_iff_lt_coeff_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  refine ⟨fun h j hj => ?_, fun h => TruncatedWittVector.ext fun i => ?_⟩
  · simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  · simpa only [WittVector.coeff_truncate] using h i i.2

private theorem field_eq_field_eq {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (field3 c x P) =
      field3 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (field3 c x) =
      field3 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [field3]) (by rintro (v | v) <;> simp [field3])
  exact RingHom.congr_fun h P

private theorem truncate_field_eq_truncate_field {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (field3 c x P) = WittVector.truncate n (field3 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (field3 c x) =
      (WittVector.truncate n).comp (field3 c x') :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [field3]) (by rintro (v | v) <;> simp [field3, h])
  exact RingHom.congr_fun e P

private theorem truncate_eq_truncate2 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h6 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  apply ((WittVector.isUnit_of_coeff_zero_ne_zero d hd).map (WittVector.truncate n)).mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h6]

private theorem map_ringHom_map_algebraMap_eq_map_algebraMap {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem map_ringHom_field_eq_gt_map_algebraMap {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (field3
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      field3 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [field_eq_field_eq]
  simp only [map_ringHom_map_algebraMap_eq_map_algebraMap]

private theorem field_zero_eq_field_coeff_zero {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    field8 c x 0 a = field3 c x (a.coeff 0) := by
  rw [field8, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem eq152 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : WittPt p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : Alg K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : VarT dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem map_eq3 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : WittPt p ι B) (Q : Alg K dep) :
    ev K dep (WittPt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, WittPt.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem eq_one_coeff_one {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : WittPt p ι S) (v : VarT dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem genPt_eq {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : Alg K dep) :
    ev K dep (genPt p dep K) Q = Q := by
  have h : (fun v : VarT dep => (genPt p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [genPt, v.2]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_field_eq_gt_map_algebraMap_fbar {γ ι : Type} (n : ℕ)
    (c : γ → WittVector p (ModP.Fbar p)) {S : Type} [CommRing S] [Algebra (ModP.Fbar p) S]
    (x : WittPt p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ModP.Fbar p) (fun _ : ι => n) x : _ →+* S)
        (field3 (fun g => WittVector.map
            (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : ι => n)) (c g))
          (genPt p (fun _ : ι => n) (ModP.Fbar p)) P)) := by
  rw [map_ringHom_field_eq_gt_map_algebraMap]
  refine truncate_field_eq_truncate_field n _ (fun l => truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_) P
  simpa [WittVector.map_coeff, genPt, hj] using
    (eq_one_coeff_one (K := ModP.Fbar p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem fn9 : MvPolynomialFactPrime := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨x2, hdU⟩ : ∃ d : Alg (ModP.Fbar p) (fun _ : σ ⊕ ν => n),
      (field3 (fun g => WittVector.map
          (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : σ ⊕ ν => n)) (c g))
        (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S) :
      (field3
          (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) x x2 := by
    rw [truncate_eq_truncate_iff_lt_coeff_eq.1 (truncate_field_eq_gt_map_algebraMap_fbar n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : x2 = 0
  · refine ⟨0, Submodule.zero_mem _, fun S _ _ _ x Θ β Z hD => absurd ?_ hD⟩
    rw [hD0 S x, h0, map_zero]
  have x3 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away x2) := IsLocalization.isDomain_localization x3
  have : CharP (Localization.Away x2) p :=
    charP_of_injective_algebraMap (algebraMap (ModP.Fbar p) (Localization.Away x2)).injective p
  let i₀ := IsScalarTower.toAlgHom (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : σ ⊕ ν => n)
    (Localization.Away x2)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away x2) x3
  let x₀ : WittPt p (σ ⊕ ν) (Localization.Away x2) :=
    WittPt.map (i₀ : _ →+* _) (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p))
  let c₀ := fun g => WittVector.map (algebraMap (ModP.Fbar p) (Localization.Away x2)) (c g)
  have h6 : (field3 c₀ x₀ 𝒜.D).coeff 0 = i₀ x2 := by
    have e := congrArg (WittVector.coeff · 0)
      (map_ringHom_field_eq_gt_map_algebraMap i₀ c (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p)) 𝒜.D)
    simp only [WittVector.map_coeff, hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ x2) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x2) x2
  let u := WittVector.mkUnit (a := hu.unit) (A := field3 c₀ x₀ 𝒜.D)
    (by rw [h6, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away x2)) = field3 c₀ x₀ 𝒜.D :=
    WittVector.coe_mkUnit _
  let Z₀ : WittPt p ζ (Localization.Away x2) := fun i =>
    ↑u⁻¹ * field3 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away x2) :=
    ↑u⁻¹ * field3 c₀ x₀ ((𝒜.β f).coeff 0)
  have h8 (i : ζ) : field3 c₀ x₀ 𝒜.D * Z₀ i = field3 c₀ x₀ ((𝒜.z f i).coeff 0) :=
      by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : field3 c₀ x₀ 𝒜.D * β₀ = field3 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away x2))
  let ι₀ : Localization.Away x2 →+* Ω₀ :=
    (algebraMap (FractionRing (Localization.Away x2)) Ω₀).comp
      (algebraMap (Localization.Away x2) (FractionRing (Localization.Away x2)))
  have h9 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away x2)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away x2) (FractionRing (Localization.Away x2)))
  let alg : Algebra (ModP.Fbar p) Ω₀ :=
    (ι₀.comp (algebraMap (ModP.Fbar p) (Localization.Away x2))).toAlgebra
  let j₀ : Localization.Away x2 →ₐ[ModP.Fbar p] Ω₀ :=
    { ι₀ with commutes' := fun _ => rfl }
  have h10 (P) : field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω₀) (c g))
      (WittPt.map (j₀ : _ →+* Ω₀) x₀) P =
        WittVector.map (j₀ : _ →+* Ω₀) (field3 c₀ x₀ P) :=
    (map_ringHom_field_eq_gt_map_algebraMap j₀ c x₀ P).symm
  have x4 (Q) :
      ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) (WittPt.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    rw [map_eq3]
    change j₀ (ev _ _ (WittPt.map (i₀ : _ →+* _) (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p))) Q) =
      _
    rw [map_eq3, genPt_eq]
  have hinj : Function.Injective
      (ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) (WittPt.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (h9 ((x4 a).symm.trans (hab.trans (x4 b))))
  have h11 : (field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω₀) (c g))
      (WittPt.map (j₀ : _ →+* Ω₀) x₀) 𝒜.D).coeff 0 ≠ 0 := by
    rw [h10, WittVector.map_coeff, h6]
    exact fun h => hu.ne_zero (h9 (h.trans (map_zero ι₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (WittPt.map (j₀ : _ →+* Ω₀) x₀)
    (WittVector.map (j₀ : _ →+* Ω₀) β₀) (WittPt.map (j₀ : _ →+* Ω₀) Z₀) hinj h11
    (fun i => by rw [field_zero_eq_field_coeff_zero, h10, h10, ← h8 i, map_mul]; rfl)
    (by rw [field_zero_eq_field_coeff_zero, h10, h10, ← hβ₀, ← map_mul])
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (ModP.Fbar p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (ModP.Fbar p) (fun _ : ζ => n) Z₀ R := by
    apply (show Function.Injective j₀ from h9)
    have e₁ := map_eq3 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := map_eq3 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, fun S _ _ _ x Θ β Z hD h14 eqGt5 hβ => ?_⟩
  rw [hW, field8, Polynomial.eval₂_X] at h14
  subst h14
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ModP.Fbar p) S).injective p
  let h15 := ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) x
  have hφ : h15 x2 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away x2 →+* S :=
    IsLocalization.lift (M := Submonoid.powers x2) (g := (h15 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ (a) : ψ (algebraMap _ (Localization.Away x2) a) = h15 a := IsLocalization.lift_eq _ a
  let f3 : Localization.Away x2 →ₐ[ModP.Fbar p] S :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap _ _ r) = _
        rw [IsScalarTower.algebraMap_apply (ModP.Fbar p)
          (Alg (ModP.Fbar p) fun _ : σ ⊕ ν => n), hψ]
        exact h15.commutes r }
  have hx (l) :
      WittVector.truncate n (x l) = WittVector.truncate n (WittPt.map (f3 : _ →+* S) x₀ l) := by
    refine truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
    have huni : (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [genPt, hj]
    change _ = f3 (i₀ ((genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p) l).coeff j))
    rw [huni]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (eq_one_coeff_one (K := ModP.Fbar p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have x5 (P) : WittVector.truncate n
      (field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ P)) := by
    rw [map_ringHom_field_eq_gt_map_algebraMap]
    exact truncate_field_eq_truncate_field n _ hx P
  have hZS (i) : WittVector.truncate n (Z i) =
      WittVector.truncate n (WittVector.map (f3 : _ →+* S) (Z₀ i)) :=
    truncate_eq_truncate2 n hD (x5 𝒜.D) (x5 _) ((eqGt5 i).trans (field_zero_eq_field_coeff_zero _ _ _))
      (by rw [← map_mul, h8 i])
  have h16 :
      WittVector.truncate n β = WittVector.truncate n (WittVector.map (f3 : _ →+* S) β₀) :=
    truncate_eq_truncate2 n hD (x5 𝒜.D) (x5 _) (hβ.trans (field_zero_eq_field_coeff_zero _ _ _))
      (by rw [← map_mul, hβ₀])
  have e := congrArg f3 hE
  rw [map_mul, map_pow, ← map_eq3 (fun _ : σ => n) f3, ← map_eq3 (fun _ : ζ => n) f3] at e
  rw [truncate_eq_truncate_iff_lt_coeff_eq.1 h16 0 hn,
    eq152 (K := ModP.Fbar p) _ (fun l j hj => truncate_eq_truncate_iff_lt_coeff_eq.1 (hx (.inl l)) j hj),
    eq152 (K := ModP.Fbar p) _ (fun i j hj => truncate_eq_truncate_iff_lt_coeff_eq.1 (hZS i) j hj)]
  exact e

end ExplicitBounds2.NSCommRingFin

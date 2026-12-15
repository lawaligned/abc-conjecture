import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Arithmetic.ExplicitBounds.MemAevalEq

noncomputable section
namespace ExplicitBounds2.NS393.NSElimEqGt
open CoreLib CoreLib.JetTheory.Jet

def elimEqGtOneVariable {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : WittPt p ι S) (Z : φ → WittPt p ζ S)
    (β : φ → WittVector p S) : WittPt p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_truncate_iff_lt_coeff_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem field_eq_field_eq {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (field3 c x P) =
      field3 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (field3 c x) =
      field3 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [field3]
    · intro v
      cases v <;> simp [field3]
  exact RingHom.congr_fun h P

private theorem truncate_field_eq_truncate_field {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (field3 c x P) = WittVector.truncate n (field3 c x' P) :=
        by
  have e : (WittVector.truncate n).comp (field3 c x) =
      (WittVector.truncate n).comp (field3 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [field3]
    · intro v
      cases v <;> simp [field3, h]
  exact RingHom.congr_fun e P

private theorem truncate_eq_truncate2 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h6 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h6]

private theorem map_ringHom_map_algebraMap_eq_map_algebraMap {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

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
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : field8 c x 0 a = field3 c x
        (a.coeff 0) := by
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
    simp only [genPt, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_field_eq_gt_map_algebraMap_fbar {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ModP.Fbar p))
    {S : Type} [CommRing S] [Algebra (ModP.Fbar p) S] (x : WittPt p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ModP.Fbar p) (fun _ : ι => n) x : _ →+* S)
        (field3
          (fun g => WittVector.map
            (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : ι => n)) (c g))
          (genPt p (fun _ : ι => n) (ModP.Fbar p)) P)) := by
  rw [map_ringHom_field_eq_gt_map_algebraMap]
  apply truncate_field_eq_truncate_field
  intro l
  rw [truncate_eq_truncate_iff_lt_coeff_eq]
  intro j hj
  simp only [genPt, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (eq_one_coeff_one (K := ModP.Fbar p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem map_elimEq_eq_elimEq {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : WittPt p ι A) (Z : φ → WittPt p ζ A) (β : φ → WittVector p A) :
    WittPt.map g (elimEqGtOneVariable x Z β) =
      elimEqGtOneVariable (WittPt.map g x) (fun f => WittPt.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem of_fbar_wittPt {γ σ ν ζ φ : Type} (ℬ : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (hW : ℬ.W =
    Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (ModP.Fbar p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S),
      (field3
          (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (ModP.Fbar p) Ω)
      (x₀ : WittPt p (σ ⊕ ν) Ω) (Z₀ : φ → WittPt p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (field3
          (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, field3
          (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        field8 (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        field8
            (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : Alg (ModP.Fbar p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (ModP.Fbar p) _ (elimEqGtOneVariable x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ModP.Fbar p) S]
          (x : WittPt p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → WittPt p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)
          (field3 c' x ℬ.D).coeff 0 ≠ 0 → field8 c' x Θ ℬ.W = 0 →
          (∀ f i, field3 c' x ℬ.D * Z f i = field8 c' x Θ (ℬ.z f i)) →
          (∀ f, field3 c' x ℬ.D * β f = field8 c' x Θ (ℬ.β f)) →
          ev (ModP.Fbar p) _ (elimEqGtOneVariable x Z β) G = 0 := by
  classical
  obtain ⟨x2, hdU⟩ : ∃ d : Alg (ModP.Fbar p) (fun _ : σ ⊕ ν => n),
      (field3
        (fun g => WittVector.map
          (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : σ ⊕ ν => n)) (c g))
        (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S),
      (field3
          (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x ℬ.D).coeff 0 =
        ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) x x2 := by
    intro S _ _ x
    rw [truncate_eq_truncate_iff_lt_coeff_eq.1 (truncate_field_eq_gt_map_algebraMap_fbar n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : x2 = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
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
  have h6 : (field3 c₀ x₀ ℬ.D).coeff 0 = i₀ x2 := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (map_ringHom_field_eq_gt_map_algebraMap i₀ c (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ x2) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x2) x2
  let u := WittVector.mkUnit (a := hu.unit) (A := field3 c₀ x₀ ℬ.D)
    (by rw [h6, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away x2)) = field3 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → WittPt p ζ (Localization.Away x2) := fun f i =>
    ↑u⁻¹ * field3 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away x2) := fun f =>
    ↑u⁻¹ * field3 c₀ x₀ ((ℬ.β f).coeff 0)
  have h8 : ∀ f i, field3 c₀ x₀ ℬ.D * Z₀ f i = field3 c₀ x₀ ((ℬ.z f i).coeff 0) :=
      fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, field3 c₀ x₀ ℬ.D * β₀ f = field3 c₀ x₀ ((ℬ.β f).coeff 0) :=
      fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away x2))
  let ι₀ : Localization.Away x2 →+* Ω₀ := (algebraMap (FractionRing (Localization.Away x2)) Ω₀).comp
    (algebraMap (Localization.Away x2) (FractionRing (Localization.Away x2)))
  have h9 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away x2)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away x2) (FractionRing (Localization.Away x2)))
  let alg : Algebra (ModP.Fbar p) Ω₀ :=
    (ι₀.comp (algebraMap (ModP.Fbar p) (Localization.Away x2))).toAlgebra
  let j₀ : Localization.Away x2 →ₐ[ModP.Fbar p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have h10 : Function.Injective j₀ := h9
  have h11 : ∀ P, field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω₀) (c g))
      (WittPt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (field3 c₀ x₀ P) :=
    fun P => (map_ringHom_field_eq_gt_map_algebraMap j₀ c x₀ P).symm
  have h14 : ∀ Q, ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) (WittPt.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [map_eq3]
    change j₀ (ev _ _ (WittPt.map (i₀ : _ →+* _) (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p))) Q) = _
    rw [map_eq3, genPt_eq]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, WittPt.map (j₀ : _ →+* Ω₀) x₀,
    fun f => WittPt.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (h10 ((h14 a).symm.trans (hab.trans (h14 b))))
  · rw [h11, WittVector.map_coeff, h6]
    intro h
    exact hu.ne_zero (h10 (h.trans (map_zero j₀).symm))
  · intro f i
    rw [field_zero_eq_field_coeff_zero, h11, h11, ← h8 f i, map_mul]
    rfl
  · intro f
    rw [field_zero_eq_field_coeff_zero, h11, h11, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (ModP.Fbar p) _ (elimEqGtOneVariable x₀ Z₀ β₀) G = 0 := by
    apply h10
    rw [map_zero, ← map_eq3, map_elimEq_eq_elimEq]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD h15 eqGt5 hβ
  have hΘ : Θ = 0 := by rwa [hW, field8, Polynomial.eval₂_X] at h15
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ModP.Fbar p) S).injective p
  let h16 := ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) x
  have hφ : h16 x2 ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away x2 →+* S :=
    IsLocalization.lift (M := Submonoid.powers x2) (g := (h16 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away x2) a) = h16 a := fun a =>
    IsLocalization.lift_eq _ a
  have h17 : ∀ r, ψ (algebraMap (ModP.Fbar p) (Localization.Away x2) r) =
      algebraMap (ModP.Fbar p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : σ ⊕ ν => n),
      hψ]
    exact h16.commutes r
  let f3 : Localization.Away x2 →ₐ[ModP.Fbar p] S := { ψ with commutes' := h17 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (WittPt.map (f3 : _ →+* S) x₀ l) := by
    intro l
    rw [truncate_eq_truncate_iff_lt_coeff_eq]
    intro j hj
    have hu : (genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [genPt, hj]
    change _ = f3 (i₀ ((genPt p (fun _ : σ ⊕ ν => n) (ModP.Fbar p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (eq_one_coeff_one (K := ModP.Fbar p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h18 : ∀ P, field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g))
      (WittPt.map (f3 : _ →+* S) x₀) P = WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ P) :=
    fun P => (map_ringHom_field_eq_gt_map_algebraMap f3 c x₀ P).symm
  have h19 : ∀ P, WittVector.truncate n
      (field3 (fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ P)) := by
    intro P
    rw [← h18]
    exact truncate_field_eq_truncate_field n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (f3 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ ℬ.D) *
        WittVector.map (f3 : _ →+* S) (Z₀ f i) =
        WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, h8 f i]
    exact truncate_eq_truncate2 n hD (h19 ℬ.D) (h19 _) ((eqGt5 f i).trans (field_zero_eq_field_coeff_zero _ _ _)) h'
  have h20 : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (f3 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ ℬ.D) *
        WittVector.map (f3 : _ →+* S) (β₀ f) =
        WittVector.map (f3 : _ →+* S) (field3 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact truncate_eq_truncate2 n hD (h19 ℬ.D) (h19 _) ((hβ f).trans (field_zero_eq_field_coeff_zero _ _ _)) h'
  have e := congrArg f3 hE
  rw [map_zero, ← map_eq3, map_elimEq_eq_elimEq] at e
  rw [← e]
  refine eq152 (K := ModP.Fbar p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact truncate_eq_truncate_iff_lt_coeff_eq.1 (hx l) j hj
  · exact truncate_eq_truncate_iff_lt_coeff_eq.1 (hZS f i) j hj
  · exact truncate_eq_truncate_iff_lt_coeff_eq.1 (h20 f) j hj

end ExplicitBounds2.NS393.NSElimEqGt

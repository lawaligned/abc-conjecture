import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.NSAlgFinEq.MapAlgebraMapVariable

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NS393.NS23
  NS393.NS23.NSAlgFinEq2 NS393.NS23.NSAlgEqGt
open CoreLib.ModP (Fbar)

namespace NSAlgFbarEq

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : ImpOptionImp Φ η ψ ζ)

theorem oneMul_eq_gt_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    oneMulProd (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (oneMulProd v u μ) := by
  simp only [oneMulProd, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem oneMul_mul_eq_oneMul {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    oneMulProd (v * w) u μ = oneMulProd v u μ * oneMulProd w 1 μ := by
  simp only [oneMulProd, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem mulOne_eq_gt_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.mulOnePow b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.mulOnePow b D v u f) := by
  simp only [ImpOptionImp.mulOnePow, ImpOptionImp.mul2, oneMul_eq_gt_eq, map_mul, map_pow]

theorem mulOne_mul_eq_mulOne {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mulOnePow b D (v * w) u f = 𝒞.mulOnePow b D v u f * 𝒞.mulOnePow b D w 1 f := by
  simp only [ImpOptionImp.mulOnePow, ImpOptionImp.mul2, oneMul_mul_eq_oneMul, Pi.mul_apply]
  ring

theorem mulOne_add_eq_mulOne {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.mulOnePow b (D + D') v u f = 𝒞.mulOnePow b D v u f * v f.2 ^ D' := by
  simp only [ImpOptionImp.mulOnePow, pow_add]
  ring

theorem elimOne_eq_gt_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.elimOneEqGtElim inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.elimOneEqGtElim inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [ImpOptionImp.elimOneEqGtElim, Sum.elim_inl, ImpOptionImp.fn22]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, oneMul_eq_gt_eq]
  · simp [ImpOptionImp.elimOneEqGtElim]
  · simp [ImpOptionImp.elimOneEqGtElim]

theorem elimOne_mul_eq_elimOne {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.elimOneEqGtElim inv (v * w) u f i = 𝒞.elimOneEqGtElim inv v u f i * 𝒞.elimOneEqGtElim inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [ImpOptionImp.elimOneEqGtElim, Sum.elim_inl, ImpOptionImp.fn22]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, oneMul_mul_eq_oneMul]
  · simp only [ImpOptionImp.elimOneEqGtElim, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [ImpOptionImp.elimOneEqGtElim, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

theorem leCoeff_zero_elimOne_one {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : NSAux32.RFiltration S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, NSAux32.LeCoeffMemMulPow Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    NSAux32.LeCoeffMemMulPow Ψ 0 m (𝒞.elimOneEqGtElim inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [ImpOptionImp.elimOneEqGtElim, Sum.elim_inl, ImpOptionImp.fn22]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [oneMulProd] using hw μ.1
  · simpa [ImpOptionImp.elimOneEqGtElim] using hw (inv f.2)
  · simpa [ImpOptionImp.elimOneEqGtElim] using (hw g).mul (hw (inv f.2))

theorem leCoeff_zero_mulOne_one {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : NSAux32.RFiltration S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, NSAux32.LeCoeffMemMulPow Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    NSAux32.LeCoeffMemMulPow Ψ 0 m (𝒞.mulOnePow b D w 1 f) := by
  simp only [ImpOptionImp.mulOnePow, ImpOptionImp.mul2, oneMulProd, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).aux409 (by ring)
end Classes

abbrev AlgFbarEqGtFin (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : Fin s => n

abbrev AlgFbarEq (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  Alg (Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def oneAddMapVariableDef (ι : Type) (ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)) :
    WittPt p Φ (AlgFbarEq p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def mapGenPtEq (ι : Type) : WittPt p ι (AlgFbarEq p Φ ι s n) :=
  WittPt.map C (genPt p (fun _ : ι => n) (Alg (Fbar p) fun _ : Φ => n))

theorem leCoeff_eqCarrier_eq_fbar (hn : 0 < n) {N : ℝ} {ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ (Fbar p) 1 (N * wdeg p 1 J)) (f : Φ) :
    NSAux32.LeCoeffMemMulPow (NS23.NSAlgEqGt.eqCarrierEqOneEqSimpa (K := Fbar p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (oneAddMapVariableDef ι ρ f) :=
  NSAux32.LeCoeffMemMulPow.one_one.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact NS23.NSAlgEqGt.map_alg_eq_gt (hρ f j (by omega))

theorem leCoeff_eqCarrier_eq_fbar_eq_fin_one (hn : 0 < n) (N : ℝ) (i : ι) :
    NSAux32.LeCoeffMemMulPow (NS23.NSAlgEqGt.eqCarrierEqOneEqSimpa (K := Fbar p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (mapGenPtEq p Φ s n ι i) :=
  fun j hj => by
    rw [mapGenPtEq, WittPt.map, WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq (by omega : j < n),
        one_mul]
    exact NS23.NSAlgEqGt.alg_eq_gt_eq_gt_eq_gt _

theorem fbar_mem_eqCarrier_eq (hn : 0 < n) (N : ℝ)
    {z : WittPt p ι (AlgFbarEq p Φ ι s n)}
    (hz : ∀ i, NSAux32.LeCoeffMemMulPow (NS23.NSAlgEqGt.eqCarrierEqOneEqSimpa (K := Fbar p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : Alg (Fbar p) fun _ : ι => n} (hR : R ∈ wtLE p _ (Fbar p) 1 k) :
    ev (Fbar p) _ z R ∈
      (NS23.NSAlgEqGt.eqCarrierEqOneEqSimpa (K := Fbar p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine NSAux32.RFiltration.aeval_mem3 _ NS23.NSAlgEqGt.monotone_eqCarrier_eq3
      NS23.NSAlgEqGt.algebraMap_alg_eq_gt (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (NS23.NSAlgEqGt.wdeg_one_le_iff_pow_le p hn a k).1 (mem_wtLE_dep_iff.1 hR a ha)
    change NS23.NSAlgEqGt.pow4 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def aevalTowerFbarTheorem : (Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[Fbar p] Alg (Fbar p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (Fbar p) _) X

theorem aevalTower_monomial_eq_mul (a : Mon fun _ : Φ => n) (r : Alg (Fbar p) fun _ : Φ => n) :
    aevalTowerFbarTheorem p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (Fbar p) (Alg (Fbar p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem aevalTower_mem_wtLE_fbar (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ wtLE p _ (Fbar p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < NS23.NSAlgEqGt.pow4 p a → H.coeff a = 0)) :
    aevalTowerFbarTheorem p Φ n H ∈ wtLE p _ (Fbar p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : wdeg p 1 a ≤ k := by
    rw [NS23.NSAlgEqGt.wdeg_one_le_iff_pow_le p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : Alg (Fbar p) fun _ : Φ => n) ∈ wtLE p _ (Fbar p) 1 k := by
    rw [mem_wtLE_dep_iff]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [aevalTower_monomial_eq_mul]
  exact mul_mem_wtLE_dep_add (hH a).1 h1

variable (p s n) in
def fbarMapGenMul (ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)) (J : Mon fun _ : Fin s => n)
    (P : Alg (Fbar p) fun _ : Φ => n) : Alg (Fbar p) fun _ : Φ => n :=
  aevalTowerFbarTheorem p Φ n ((ev (Fbar p) _ (mapGenPtEq p Φ s n Φ * oneAddMapVariableDef Φ ρ) P).coeff J)

theorem mem_wtLE_one_mul_add (hn : 0 < n) {N : ℕ} {ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ (Fbar p) 1 (N * wdeg p 1 J)) {t : ℕ}
    (J : Mon fun _ : Fin s => n) (tendstoAtTop : wdeg p 1 J ≤ t) {k : ℕ} {P : Alg (Fbar p) fun _ : Φ => n}
    (hP : P ∈ wtLE p _ (Fbar p) 1 k) : fbarMapGenMul p s n ρ J P ∈ wtLE p _ (Fbar p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := fbar_mem_eqCarrier_eq hn (N : ℝ)
    (fun f => ((leCoeff_eqCarrier_eq_fbar_eq_fin_one (s := s) hn (N : ℝ) f).mul (leCoeff_eqCarrier_eq_fbar (ι := Φ) hn hρ f)).aux409
        (by ring)) hP
  refine aevalTower_mem_wtLE_fbar hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_wtLE_dep_iff.2 fun b hb => ((mem_wtLE_dep_iff.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left tendstoAtTop (Nat.cast_nonneg N))

variable (p s n) in
def mulOneOptionOne {η ψ ζ : Type} [Fintype η] (𝒞 : ImpOptionImp Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)) (f : ψ × Φ)
    (R : Alg (Fbar p) fun _ : ζ ⊕ Option Φ => n) :
    AlgFbarEq p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.mulOnePow b E (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (Fbar p) _ (mapGenPtEq p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimOneEqGtElim inv
        (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ) 1 f) R

theorem mulOne_mem_eqCarrier_eq (hn : 0 < n) {N : ℝ} {ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ (Fbar p) 1 (N * wdeg p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : ImpOptionImp Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : Alg (Fbar p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ wtLE p _ (Fbar p) 1 k) :
    mulOneOptionOne p s n 𝒞 inv b E ρ f R ∈
      (NS23.NSAlgEqGt.eqCarrierEqOneEqSimpa (K := Fbar p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := NS23.NSAlgEqGt.eqCarrierEqOneEqSimpa (K := Fbar p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, NSAux32.LeCoeffMemMulPow Ψ 0 (n - 1) (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ g) := leCoeff_eqCarrier_eq_fbar hn hρ
  have h6 : (𝒞.mulOnePow b E (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    NS23.NSAlgEqGt.pow_mem_zero Ψ
        (by simpa using leCoeff_zero_mulOne_one 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have x2 := fbar_mem_eqCarrier_eq hn N (z := mapGenPtEq p Φ s n (ζ ⊕ Option Φ) *
    𝒞.elimOneEqGtElim inv (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((leCoeff_eqCarrier_eq_fbar_eq_fin_one hn N i).mul (leCoeff_zero_elimOne_one 𝒞 inv hw f i)).aux409 (by ring)) hR
  unfold mulOneOptionOne
  simpa only [zero_add] using Ψ.mul h6 x2
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (Fbar p) S]

variable (n) in
def aevalTowerFbarEq (v : WittPt p Φ S) (y : WittPt p ι S) :
    (Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : ι => n) →ₐ[Fbar p] S :=
  aevalTower (ev (Fbar p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def mkₐFbarComp (v : WittPt p Φ S) (y : WittPt p ι S) :
    (AlgFbarEq p Φ ι s n) →ₐ[Fbar p] NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t :=
  (Ideal.Quotient.mkₐ (Fbar p) _).comp (mapAlgHom (aevalTowerFbarEq n v y))

theorem mkₐFbarComp_eq_spanEq_map (v : WittPt p Φ S) (y : WittPt p ι S)
    (P : AlgFbarEq p Φ ι s n) :
    mkₐFbarComp s t v y P = Ideal.Quotient.mk (NS23.NSAlgFinEq2.spanEqGt p S s n t)
      (MvPolynomial.map (aevalTowerFbarEq n v y : (Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

theorem mkₐFbarComp_map_eq_eval₂Hom (v : WittPt p Φ S) (y : WittPt p ι S) (P : AlgFbarEqGtFin p Φ s n) :
    mkₐFbarComp s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (Fbar p) _
          fun f => WittVector.map (algebraMap S (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t))
          (v f)).toRingHom
        (fun x : VarT (fun _ : Fin s => n) =>
            (NS23.NSAlgFinEq2.mapGenPtDef p S s n t x.1.1).coeff x.1.2) P := by
  have h : (mkₐFbarComp (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (Fbar p) _
          fun f => WittVector.map (algebraMap S (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t))
          (v f)).toRingHom
        (fun x : VarT (fun _ : Fin s => n) =>
            (NS23.NSAlgFinEq2.mapGenPtDef p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [mkₐFbarComp, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, aevalTowerFbarEq,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, NS23.NSAlgFinEq2.spanEq_eq_algebraMap_algFin]
      exact (eq_map_ringHom (IsScalarTower.toAlgHom (Fbar p) S (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [mkₐFbarComp, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        NS23.NSAlgFinEq2.mapGenPtDef, WittPt.map, WittVector.map_coeff, NSEq13.genPt_one_coeff_one_eq]
  exact DFunLike.congr_fun h P

theorem map_mkₐFbarComp_toRingHom_oneAdd (v : WittPt p Φ S) (y : WittPt p ι S)
    (ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)) (f : Φ) :
    WittVector.map (mkₐFbarComp s t v y).toRingHom (oneAddMapVariableDef ι ρ f) =
      NS23.NSAlgFinEq2.oneAddMap ρ
          (fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g))
              (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) f := by
  rw [oneAddMapVariableDef, map_add, map_one, NS23.NSAlgFinEq2.oneAddMap]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact mkₐFbarComp_map_eq_eval₂Hom v y _

theorem truncate_map_mkₐFbarComp_toRingHom (v : WittPt p Φ S) (y : WittPt p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (mkₐFbarComp s t v y).toRingHom
      (mapGenPtEq p Φ s n ι i)) = WittVector.truncate n (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (y
          i)) := by
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [WittVector.map_coeff, NS23.NSAlgFinEq2.mapAlgebraMapVariable, WittVector.map_coeff, mapGenPtEq, WittPt.map,
    WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mkₐFbarComp, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, aevalTowerFbarEq, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        NS23.NSAlgFinEq2.spanEq_eq_algebraMap_algFin]
  rfl

theorem fbar_eq_mkₐFbarComp_fbar {ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)} (v : WittPt p Φ S)
    {v' : WittPt p Φ (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)}
    (hv' : ∀ g, NSEq.LtCoeffEq n (v' g) (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g) *
      NS23.NSAlgFinEq2.oneAddMap ρ
          (fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g))
              (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) g))
    (P : Alg (Fbar p) fun _ : Φ => n) :
    ev (Fbar p) _ v' P = mkₐFbarComp s t v v
        (ev (Fbar p) _ (mapGenPtEq p Φ s n Φ * oneAddMapVariableDef Φ ρ) P) := by
  rw [eq_map_ringHom]
  refine DFunLike.congr_fun (eq152 fun g => ?_) P
  rw [NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 (hv' g)]
  simp only [WittPt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_map_mkₐFbarComp_toRingHom, map_mkₐFbarComp_toRingHom_oneAdd]

theorem aevalTower_eq_fbar_aevalTower (v : WittPt p Φ S)
    (H : Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : Φ => n) :
    aevalTowerFbarEq n v v H = ev (Fbar p) _ v (aevalTowerFbarTheorem p Φ n H) := by
  have h : aevalTowerFbarEq n v v = (ev (Fbar p) _ v).comp (aevalTowerFbarTheorem p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, aevalTowerFbarEq, aevalTowerFbarTheorem, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, aevalTowerFbarEq, aevalTowerFbarTheorem, aevalTower_X, eq_one_coeff_one]
  exact DFunLike.congr_fun h H

theorem mulOne_eq_gt_map (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : ImpOptionImp Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : WittPt p Φ (AlgFbarEqGtFin p Φ s n)} (v : WittPt p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : WittPt p Φ (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)}
    (hv' : ∀ g, NSEq.LtCoeffEq n (v' g) (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g) *
      NS23.NSAlgFinEq2.oneAddMap ρ
          (fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g))
              (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) g))
    (f : ψ × Φ) (R : Alg (Fbar p) fun _ : ζ ⊕ Option Φ => n) :
    fn80 (𝒞.mulOnePow b E v'
        (fun j => Units.map (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t :
          WittVector p S →* WittVector p (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)) (u j)) f) R
        (𝒞.elimOneEqGtElim inv v'
          (fun j => Units.map (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t :
            WittVector p S →* WittVector p (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)) (u j)) f) =
      algebraMap S (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t) ((𝒞.mulOnePow b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        mkₐFbarComp s t v (𝒞.elimOneEqGtElim inv v u f) (mulOneOptionOne p s n 𝒞 inv b E ρ f R) := by
  set Ψ := mkₐFbarComp s t v (𝒞.elimOneEqGtElim inv v u f) with hΨ
  set w := NS23.NSAlgFinEq2.oneAddMap ρ
      (fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g))
          (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) with x2
  set u' := fun j =>
    Units.map (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t : WittVector p S →* WittVector p
        (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => map_mkₐFbarComp_toRingHom_oneAdd v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (AlgFbarEq p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.mulOnePow b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.mulOnePow b E v u f).coeff 0) *
        Ψ ((𝒞.mulOnePow b E (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.mulOnePow b E v' u' f).coeff 0 =
        (𝒞.mulOnePow b E
            ((fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← mulOne_eq_gt_eq, ← mulOne_eq_gt_eq]
      refine congrArg (fun x => 𝒞.mulOnePow b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, mulOne_mul_eq_mulOne, WittVector.mul_coeff_zero, hu', mulOne_eq_gt_eq, NS23.NSAlgFinEq2.mapAlgebraMapVariable,
        WittVector.map_coeff,
      ← hw, ← h1, mulOne_eq_gt_eq, WittVector.map_coeff]
    rfl
  have he : ev (Fbar p) _ (𝒞.elimOneEqGtElim inv v' u' f) R =
      Ψ (ev (Fbar p) _ (mapGenPtEq p Φ s n (ζ ⊕ Option Φ) * 𝒞.elimOneEqGtElim inv
          (oneAddMapVariableDef (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [eq_map_ringHom]
    refine DFunLike.congr_fun (eq152 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.elimOneEqGtElim inv v' u' f i) =
        WittVector.truncate n (𝒞.elimOneEqGtElim inv
            ((fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g)) * w) u' f i) := by
      rw [← elimOne_eq_gt_eq, ← elimOne_eq_gt_eq]
      refine congrArg (fun x => 𝒞.elimOneEqGtElim inv x _ f i) (funext fun g => ?_)
      exact NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 (hv' g)
    rw [e1, elimOne_mul_eq_elimOne, map_mul, hu', elimOne_eq_gt_eq]
    simp only [WittPt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_map_mkₐFbarComp_toRingHom]
    congr 1
    all_goals first | rfl | rw [elimOne_eq_gt_eq] | rw [← hw, ← h1, elimOne_eq_gt_eq]
  rw [fn80, hg, he, mulOneOptionOne, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
def fbarEqGt (ζ : Type) : Alg (Fbar p) (fun _ : Option Φ => n) →ₐ[Fbar p] Alg (Fbar p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (Fbar p) _ fun o => genPt p (fun _ : ζ ⊕ Option Φ => n) (Fbar p) (Sum.inr o)

theorem fbar_fbarEq_eq_fbar {ζ S : Type} [CommRing S] [Algebra (Fbar p) S] (z : WittPt p (ζ ⊕ Option Φ) S)
    (X : Alg (Fbar p) fun _ : Option Φ => n) :
    ev (Fbar p) _ z (fbarEqGt p n ζ X) = ev (Fbar p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (Fbar p) _ z).comp (fbarEqGt p n ζ) = ev (Fbar p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, fbarEqGt, eq_one_coeff_one]
    rw [NSEq13.genPt_dep_coeff_eq (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, eq_one_coeff_one]
    rfl
  exact DFunLike.congr_fun h X

theorem fbarEq_mem_wtLE_fbar {ζ : Type} (hn : 0 < n) {X : Alg (Fbar p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ wtLE p _ (Fbar p) 1 c) : fbarEqGt p n ζ X ∈ wtLE p _ (Fbar p) 1 c := by
  have h : aeval (fun v : VarT (fun _ : Option Φ => n) =>
      (genPt p (fun _ : ζ ⊕ Option Φ => n) (Fbar p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (NSAux32.eqCarrierEqAbsMem (Fbar p) fun v : VarT (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine NSAux32.RFiltration.aeval_mem3 _ (NSAux32.monotone_eqCarrier4 _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact NSAux32.mem_eqCarrier_zero3 _ a)
      (fun v : VarT (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [NSEq13.genPt_dep_coeff_eq v.2]
      exact NSAux32.mem_eqCarrier _ _
    · exact Int.le_floor.2
        (by exact_mod_cast (NS23.NSAlgEqGt.wdeg_one_le_iff_pow_le p hn a c).1 (mem_wtLE_dep_iff.1 hX a ha))
  have e : fbarEqGt p n ζ X = aeval (fun v : VarT (fun _ : Option Φ => n) =>
      (genPt p (fun _ : ζ ⊕ Option Φ => n) (Fbar p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_wtLE_dep_iff]
  intro b hb
  rw [NS23.NSAlgEqGt.wdeg_one_le_iff_pow_le p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem mem_wtLE_fbar_one [Finite Φ] (clear : NSAlgAlgEq.FactPrimeField28) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : ImpOptionImp Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : Alg (Alg (Fbar p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ wtLE p _ (Fbar p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < NS23.NSAlgEqGt.pow4 p a → H.coeff a = 0)) :
    ∃ R' : Alg (Fbar p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ wtLE p _ (Fbar p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] (v : WittPt p Φ S) (u : η → (WittVector p S)ˣ),
        ev (Fbar p) _ (𝒞.elimOneEqGtElim inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTowerFbarEq n v (𝒞.elimOneEqGtElim inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : Alg (Fbar p) fun _ : Φ => n) (hh : h ∈ wtLE p _ (Fbar p) 1 c) =>
      clear p (Fbar p) Φ n c h hn hh
  choose arg2 x2 h6 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * fbarEqGt p n ζ (arg2 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : wdeg p 1 a ≤ k := by
      rw [NS23.NSAlgEqGt.wdeg_one_le_iff_pow_le p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : Alg (Fbar p) fun _ : ζ ⊕ Option Φ => n) ∈ wtLE p _ (Fbar p) 1 k := by
      rw [mem_wtLE_dep_iff]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := fbarEq_mem_wtLE_fbar (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_wtLE_dep_iff.2 fun b hb => le_of_eq (mem_wtEq_dep_iff.1 (x2 (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_wtLE_dep_add h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : Mon fun _ : ζ ⊕ Option Φ => n) (r : Alg (Fbar p) fun _ : Φ => n),
        aevalTowerFbarEq n v (𝒞.elimOneEqGtElim inv v u f) (monomial a r) =
          ev (Fbar p) _ v r * ev (Fbar p) _ (𝒞.elimOneEqGtElim inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (Fbar p) (fun _ : Φ => n) v).toRingHom
          (fun x : VarT (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.elimOneEqGtElim inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.elimOneEqGtElim inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, fbar_fbarEq_eq_fbar, e, h6 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

end NSAlgFbarEq

end ExplicitBounds2.NS393.Zero4

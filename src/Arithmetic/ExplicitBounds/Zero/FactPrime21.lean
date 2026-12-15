import Arithmetic.ExplicitBounds.Zero.VarTEqGt
import Arithmetic.ExplicitBounds.Zero.AevalEqGtPowElim

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial NSAux32 CoreLib.JetTheory.Jet Arithmetic2.V.EffectiveForm
open NS393.Zero4.NSAddCoeffEq

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem mem_carrierEq_iff_pred {κ S : Type} [CommRing S] {t : ℕ} {P : Alg S fun _ : κ => m + 1} :
    P ∈ carrierEqAbsEq p m κ S t ↔ Pred43 p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem aevalEq_rename_inlOne_eq {μ ν Ω : Type} [Field Ω] (q : Alg Ω fun _ : μ => m + 1) :
    aevalEqGtPowElim p m μ ν Ω (rename (inlOneDefAevalEqField (m := m) (ν := ν)) q) =
      Polynomial.C (rename (inlOneDefAevalEqField (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [aevalEqGtPowElim]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [aevalEqGtPowElim, aeval_X]
    simp [inlOneDefAevalEqField]

private theorem map_aevalEq_toRingHom_genPt {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (aevalEqGtPowElim p m μ ν Ω).toRingHom
        (CoreLib.JetTheory.Jet.genPt p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (CoreLib.JetTheory.Jet.genPt p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [CoreLib.JetTheory.Jet.genPt, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalEqGtPowElim]
    erw [aeval_X]
    rfl
  · simp

private theorem map_eq_comp_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem map_eval₂HomMapAlgebraMap_eq {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : WittPt p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (NSEq.eval₂HomMapAlgebraMap p K z f) = NSEq.eval₂HomMapAlgebraMap p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [NSEq.eval₂HomMapAlgebraMap, coe_eval₂Hom]
  rw [eval₂_comp_left, map_eq_comp_map, hφ]
  rfl

omit [Fact p.Prime] in
private theorem aevalEq_monomial_eq_monomial_eqGt_monomial {μ ν Ω : Type} [Field Ω] (b : Mon fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    aevalEqGtPowElim p m μ ν Ω (monomial b c) = Polynomial.monomial (eqGt6 p m b) (monomial b c) := by
  classical
  rw [aevalEqGtPowElim, aeval_monomial, monomial_eq, eqGt6, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem aevalEq_coeff_eq_eqGt {μ ν Ω : Type} [Field Ω] (P : Alg Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : Mon fun _ : μ ⊕ ν => m + 1) :
    ((aevalEqGtPowElim p m μ ν Ω P).coeff k).coeff a = if eqGt6 p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [aevalEq_monomial_eq_monomial_eqGt_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : eqGt6 p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem eval₂HomMapAlgebraMap_eq_gt_map_rename_inlOne {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : WittPt p ι (Alg Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, Pred43 p m t ((NSEq.eval₂HomMapAlgebraMap p K x₀ f).coeff r)) :
    (NSEq.eval₂HomMapAlgebraMap p K
        (fun l => WittVector.map (rename (inlOneDefAevalEqField (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        genPt p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      eq13 p m μ ν Ω t (p ^ j) := by
  classical
  set R := Alg Ω fun _ : μ ⊕ ν => m + 1
  set eq_gt_eq_gt2 : (Alg Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (inlOneDefAevalEqField (m := m) (ν := ν))
  set x₁ : WittPt p ι R := fun l => WittVector.map eq_gt_eq_gt2.toRingHom (x₀ l) with hx₁
  set y : WittPt p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    genPt p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have h6 : (aevalEqGtPowElim p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change aevalEqGtPowElim p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : eq_gt_eq_gt2.toRingHom.comp (algebraMap K (Alg Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [eq_gt_eq_gt2, IsScalarTower.algebraMap_apply K Ω R]
  have h8 : (fun l => WittVector.map (aevalEqGtPowElim p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact aevalEq_rename_inlOne_eq _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, map_aevalEq_toRingHom_genPt,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (aevalEqGtPowElim p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [aevalEqGtPowElim, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (aevalEqGtPowElim p m μ ν Ω).toRingHom (NSEq.eval₂HomMapAlgebraMap p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [map_eval₂HomMapAlgebraMap_eq _ h6, ← h8]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact eval₂_add_sub_eval₂_mem _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map eq_gt_eq_gt2.toRingHom (NSEq.eval₂HomMapAlgebraMap p K x₀ f)) := by
    rw [map_eval₂HomMapAlgebraMap_eq _ hRK, map_eval₂HomMapAlgebraMap_eq _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (carrierEqAbsEq p m (μ ⊕ ν) Ω t)
  have h9 : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (mem_carrierEq_iff_pred.2 (pred_rename (hx₀ r (hr.trans hj))))
  have h10 : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, add_coeff_eq_coeff _ _ _ h9,
      WittVector.map_coeff, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h10, sub_self]
  have h11 : B.coeff j = aevalEqGtPowElim p m μ ν Ω ((NSEq.eval₂HomMapAlgebraMap p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [mem_iff_mem_support]
  intro a ha
  rcases le_or_gt (p ^ j) (eqGt6 p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := aevalEq_coeff_eq_eqGt (p := p) ((NSEq.eval₂HomMapAlgebraMap p K (x₁ + y) f).coeff j) (eqGt6
      p m a) a
  simp only [ite_true] at hc
  have hk : (aevalEqGtPowElim p m μ ν Ω ((NSEq.eval₂HomMapAlgebraMap p K (x₁ + y) f).coeff j)).coeff (eqGt6 p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (eqGt6 p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', h11]
    simp [not_le.2 hlt]
  have hab : Pred43 p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (eqGt6 p m a)) :=
    mem_carrierEq_iff_pred.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem aeval_eq_gt_coeff_zero_map {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : WittPt p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (NSEq.eval₂HomMapAlgebraMap p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, NSEq.eval₂HomMapAlgebraMap,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem notMem_map_inl_eq {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : WittPt p (σ ⊕ ν) Ω) (h0 : ∀ i, (NSEq.eval₂HomMapAlgebraMap p K x (ρ i)).coeff 0 = 0)
    (tendstoAtTop : (NSEq.eval₂HomMapAlgebraMap p K x (eqGt ρ)).coeff 0 ≠ 0) :
    Not_memAevalEq (Finset.univ.map Function.Embedding.inl)
      (fun i => (elimZeroEq (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v fn94 hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [elimZeroEq, aeval_eq_gt_coeff_zero_map] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (NSEq.eval₂HomMapAlgebraMap p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have h6 : N.det ≠ 0 := by
      have h1 : φ (eqGt ρ) = N.det := by
        rw [eqGt, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using tendstoAtTop
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [elimZeroEq, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aeval_eq_gt_coeff_zero_map] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => fn94 _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero h6 hN
    funext l
    cases l with
    | inl s => exact fn94 _ (by simp)
    | inr j => exact congrFun hz j

private theorem one_le_pow_one {μ ν : Type} (v : VarT fun _ : μ ⊕ ν => m + 1) :
    1 ≤ pow4 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold pow4
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem one_le_weight_varT_eq_gt_add {μ ν : Type} {b : Mon fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : VarT fun _ : μ ⊕ ν => m + 1 => pow4 p m v.1.2) b := by
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.mp hb
  have h6 : b v ≠ 0 := by simpa using fn94
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr h6
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • pow4 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero h6 (Nat.pos_iff_ne_zero.mp (one_le_pow_one v)))
    _ ≤ ∑ x ∈ b.support, b x • pow4 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • pow4 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem le_eqGt {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : Alg Ω fun _ : μ ⊕ ν => m + 1) (hF : Pred43 p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ eq13 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (eq7 p m w F).support, d ≤ eqGt6 p m a := by
  classical
  intro a ha
  set wt : Mon (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : VarT fun _ : μ ⊕ ν => m + 1 => pow4 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ eqGt6 p m b ∨ w + 1 ≤ weightVarTEq2 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [eq7, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : VarT fun _ : μ ⊕ ν => m + 1 => pow4 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc h6
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact h6 (by rw [hbc])
        have h1 : 1 ≤ wt b := one_le_weight_varT_eq_gt_add (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have h6 : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr h6) with h1 | h1
  · exact h1
  · exfalso
    have h4 : weightVarTEq2 p m a = w := hwa
    omega

private theorem eval_map_algebraMap_eq {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : WittPt p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = NSEq.eval₂HomMapAlgebraMap p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem eval₂_map_algebraMap_eq {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : WittPt p ι (Alg Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = NSEq.eval₂HomMapAlgebraMap p K y
        P := by
  rw [MvPolynomial.eval₂_map, map_eq_comp_map]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (Alg Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem factPrime119 : FactPrimeImpFactPrime16 := by
  intro x2 x3 x4 p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV h6 h8 h9 x5 I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (NSEq.eval₂HomMapAlgebraMap p K x (ρ i)).coeff 0 = 0 := fun i =>
    (h6 i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, x6, x7⟩ := x4 p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (elimZeroEq (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [elimZeroEq, Sum.elim_inr, eval_map_algebraMap_eq]
        exact h6 i)
    (notMem_map_inl_eq ρ x h0 h8) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [elimZeroEq, Sum.elim_inr, MvPolynomial.pderiv_map, eval_map_algebraMap_eq]
        exact h9 i k)
  have h10 : ∀ i, ∀ r ≤ m, Pred43 p m (w + 1) ((NSEq.eval₂HomMapAlgebraMap p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := x7 (.inr i) (by simp) r hr
    simp only [elimZeroEq, Sum.elim_inr, eval₂_map_algebraMap_eq] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have x8 := (x2 p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have h11 := varT_add x2 x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (varT_eq_gt_elim_zero_eq (ν := ν) x v x₀ x6) x8
  let x'' : WittPt p (σ ⊕ ν) (Alg Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (inlOneDefAevalEqField (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        genPt p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (inlOneDefAevalEqField (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : WittPt p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        genPt p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have tendstoAtTop : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', tendstoAtTop] at h11
  obtain ⟨x9, h14⟩ := x3 p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w x5 h11
  rw [← h14] at hI
  obtain ⟨E, hE⟩ := hV
  have h15 := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at h15
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ wtGE p (fun _ : ν => m + 1) K 1 θ})) ≤ eq13 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : VarT fun _ : ν => m + 1 =>
            (NSEq.eval₂HomMapAlgebraMap p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have h16 : ev K (fun _ : ν => m + 1)
          (fun i => NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            VarT fun _ : ν => m + 1 =>
              (NSEq.eval₂HomMapAlgebraMap p K (genPt p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [h16, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact eq_gt_add_one_eval₂HomMapAlgebraMap_genPt_eq x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aeval_mem_mul_pow _ (fun u => eval₂HomMapAlgebraMap_eq_gt_map_rename_inlOne (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (h10 u.1.1)) hP
  have hmem := hsub h15
  rw [map_mul, map_pow, eq_gt_add_one_eval₂HomMapAlgebraMap_genPt_eq x'' (eqGt ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((NSEq.eval₂HomMapAlgebraMap p K x'' (eqGt ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeff_eval₂HomMapAlgebraMap_coeff_zero x _ x'' h11]
    exact h8
  have := le_eqGt _ _ x9 hu hmem I hI
  rwa [eqGt_eq_sum_pdeg] at this

end ExplicitBounds2.NS393.Zero4

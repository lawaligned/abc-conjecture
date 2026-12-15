import Arithmetic.ExplicitBounds.Zero.EqCarrierEqAbsLt
import Arithmetic.ExplicitBounds.Zero.EqGtPderiv

section

noncomputable section

namespace ExplicitBounds2.NS393.Zero4

open MvPolynomial NSAux32 CoreLib.JetTheory.Jet NS393.NS36
  NS393.NS36.NSEqGtLt
open NS393.Zero4.NSAdjugateTotalDegree

section Sec143

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem eq_gt_pderiv_map (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (eqGtPderiv p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem zero_lt_addOne {m : ℕ} (v : Fin s × Fin m) : 0 < NSEq.addOneMul p v := by
  unfold NSEq.addOneMul
  have := (Fact.out : p.Prime).pos
  positivity

private theorem eqGt_totalDegree_le2 {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (eqGtPderiv p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((NS36.NSEqGtLt.pderiv_totalDegree_le_totalDegree l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebraMap_pre_eq {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem pre_zero_eq_zero {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMap_pre_eq ⟨0, map_zero _⟩, map_zero])

end Sec143

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem eqGt_eq_fractionRing_mvPolynomial {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (eqGtPderiv p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    eqGtOmitFact (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (eqEq2 (eq8 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (NSEq.addOneMul p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      eqGtOmitFact (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (eqEq2 (eqCarrierEqAbsLt (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (eqGtPderiv p f).det)
          (NSEq.addOneMul p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      eqGtOmitFact (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (eqEq2 (NSAdjugateTotalDegree.eq59 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (eqGtPderiv p
            f).det hΔ)
          (NSEq.addOneMul p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (eqGtPderiv p f).det with x2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have h8 : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (NSEq.mvPolynomialFinDef F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (NSEq.mvPolynomialFinDef F (t + 1) m)).injective p
  set S := NSEq.mvPolynomialFinDef F (t + 1) m with hS
  have h9 : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have h10 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (eq8 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((eqGtPderiv p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugate_totalDegree_le_sub (eqGtPderiv p f) (eqGt_totalDegree_le2 f hf) i l
  have hinv : ∀ k i l, algebraMapEqGtDet p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((eqGtPderiv p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [algebraMapEqGtDet, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h8, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), ltZeroDefEqGtImp (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [ltZeroDefEqGtImp, hk, dite_true]
  have h6 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have h11 : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (eqCarrierEqAbsLt (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have h14 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (NSAdjugateTotalDegree.eq59 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have h15 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have h16 : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨eqGt_mem_mul_add (F := F) p f g hf m _ (monotone_eqEq2 (monotone22 F) _ _)
    (fun r => by rw [h9]; exact mem_eqEq2 _ _ (h10 _ le_rfl)) 0 1 0 0
    (fun l => mem_eqEq2 _ _ (h10 _ le_rfl))
    (fun k i l => mem_eqEq2 _ _ (h10 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert mem_eqEq (eq8 F) (NSEq.addOneMul p) 1 (l, ⟨k, hk⟩) using 2
      simp [NSEq.addOneMul])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine eqGt_mem_mul_add (F := F) p f g hf m _ (monotone_eqEq2 (monotone_eqCarrier_eq Δ) _ _)
      (fun r => by
        rw [h9]
        exact mem_eqEq2 _ _ (h11 _ (algebraMap K R r) le_rfl (by simp [h15])))
      0 2 1 1
      (fun l => mem_eqEq2 _ _ (h11 _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => mem_eqEq2 _ _ (by
        rw [h16]
        exact h11 _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotone_eqEq2 (monotone_eqCarrier_eq Δ) _ _ ?_
          (mem_eqEq (eqCarrierEqAbsLt (L := F) Δ) (NSEq.addOneMul p) 0 _)
        have := h6 k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine eqGt_mem_mul_add (F := F) p f g hf m _ (monotone_eqEq2 (monotone17 Δ hΔ) _ _)
      (fun r => by
        rw [h9]
        exact mem_eqEq2 _ _ (h14 _ 0 (algebraMap K R r) (by simp [h15])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => mem_eqEq2 _ _ (h14 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => mem_eqEq2 _ _ (h14 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((eqGtPderiv p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((eqGtPderiv p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [h6 k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotone_eqEq2 (monotone17 Δ hΔ) _ _ ?_
          (mem_eqEq (NSAdjugateTotalDegree.eq59 (L := F) Δ hΔ) (NSEq.addOneMul p) 0 _)
        have := h6 k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section Sec146

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem aeval_eq_gt_coeff {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (eqGtPderiv p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (eqGtPderiv p f).det ^ (2 *
          NSEq.addOneMul p v)) *
        eqGtOmitFact (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : WittPt p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (eqGtPderiv p f).det ^ (2 * NSEq.addOneMul p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (NSEq.eval₂HomMapAlgebraMap p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (eqGtPderiv p f).det with x2
  obtain ⟨hι, hgen⟩ := letI2 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let f3 : Fin (t + 1) × Fin m → U := fun v' =>
    (NSEq.eval₂HomMapAlgebraMap p K (eqGtTheorem p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have r3 : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * NSEq.addOneMul p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ f3 (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun h8 : Fin (t + 1) × ℕ => (x h8.1).coeff h8.2
  have h9 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have h10 : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun h8 : Fin (t + 1) × ℕ => (x h8.1).coeff h8.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, h9, aeval_X]
  have h11 : ∀ v', ψ (f3 v') = (NSEq.eval₂HomMapAlgebraMap p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have h14 := map_eval₂HomMapAlgebraMap_eq p ψ (eqGtTheorem p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (eqGtTheorem p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact h9 l n
    rw [hx] at h14
    rw [← h14, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun h8 : Fin (t + 1) × ℕ => (x h8.1).coeff h8.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← h9, ← map_pow, ← map_mul, r3, ← AlgHom.coe_toRingHom, eval₂_comp_left, h10]
  congr 1
  funext v'
  exact h11 v'

end Sec146

theorem factPrime5 : FactPrimeField14 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h8 : ∀ (A : Type) [CommRing A] [Algebra K A] (x : WittPt p (Fin (t + 1)) A),
      (NSEq.eval₂HomMapAlgebraMap p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (eqGtPderiv p f).det := by
    intro A _ _ x
    rw [eval₂HomMapAlgebraMap_coeff_zero_eq_aeval_eq_gt, eq_gt_pderiv_map]
  by_cases hΔ : (eqGtPderiv p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [h8, hΔ, map_zero, zero_pow (by have := zero_lt_addOne (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (eqGtPderiv p f).det with x2
  set d : F := algebraMap R F Δ with hd
  have h6 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := totalDegree_le3 (eqGtPderiv p f) (fun _ => g) (eqGt_totalDegree_le2 f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have h9 : ∀ v : Fin (t + 1) × Fin m,
      ((NSEq.addOneMul p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [NSEq.addOneMul]
  let ξ : Fin (t + 1) × Fin m → NSEq.mvPolynomialFinDef F (t + 1) m :=
      fun v => eqGtOmitFact (F := F) p f m v.2 v.1
  let field47 : Fin (t + 1) × Fin m → NSEq.mvPolynomialFinDef F (t + 1) m :=
      fun v => C (d ^ (2 * NSEq.addOneMul p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have h10 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' h10, pow_add, Nat.add_sub_cancel' h10]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (field47 v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (eqGt_eq_fractionRing_mvPolynomial f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * NSEq.addOneMul p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * NSEq.addOneMul p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := h6 v.2
      have hw := h9 v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → NSEq.mvPolynomialFinDef R (t + 1) m := fun v =>
    ∑ b ∈ (field47 v).support, monomial b (pre ((field47 v).coeff b))
  have h11 : ∀ v b, (η v).coeff b = pre ((field47 v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, pre_zero_eq_zero hinj]
  have h14 : ∀ v, map (algebraMap R F) (η v) = field47 v := fun v => by
    ext b
    rw [coeff_map, h11, algebraMap_pre_eq (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, h11] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * NSEq.addOneMul p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, pre_zero_eq_zero hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((eqGt_eq_fractionRing_mvPolynomial f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [h9] at h1
    push_cast at h1 ⊢
    linarith
  · rw [h11]
    have hr := (eqGt_eq_fractionRing_mvPolynomial f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * NSEq.addOneMul p v) = algebraMap R F (pre ((field47 v).coeff
        b)) := by
      rw [algebraMap_pre_eq (hexists v b)]
      change _ = (C (d ^ (2 * NSEq.addOneMul p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases totalDegree_le_add_mul Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((field47 v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * NSEq.addOneMul p v : ℕ) : ℤ) := by
        have hw := h9 v
        have hq := h6 v.2
        have x3 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * NSEq.addOneMul p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          NSEq.addOneMul p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [h8]
    exact aeval_eq_gt_coeff f m hΔ η h14 A x v

end ExplicitBounds2.NS393.Zero4

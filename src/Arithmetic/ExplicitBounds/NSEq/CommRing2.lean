import Arithmetic.ExplicitBounds.NSEq.LogValue
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.MapEqGtEqEqGt

noncomputable section

namespace ExplicitBounds2.NSEq

open MvPolynomial NSAux32 CoreLib.JetTheory.Jet

section Sec139

variable (p : ℕ) [Fact p.Prime]

private abbrev optionFinDef (s m : ℕ) := Option (Fin s) × Fin m

private def addOneMul2 {s m : ℕ} (v : optionFinDef s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def powAddOneDefCommRing {s m : ℕ} (v : optionFinDef s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def eqGtOneEq {A : Type} [CommRing A] {s m : ℕ} (y : optionFinDef s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  eqGtAbs p 1 (fun j => y (none, j)) ^ n * eqGtAbs p 1 (fun j => y (some i, j))

private def eqGtImpMvPolynomial (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (optionFinDef s m) R :=
  (eqGtOneEq p (X : optionFinDef s m → MvPolynomial (optionFinDef s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def absNoneEqGtInl (R : Type) [CommRing R] {s m : ℕ} :
    optionFinDef s m → MvPolynomial (optionFinAdd s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def absNoneEqGtPow {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : optionFinDef s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def sumMemAeval (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : mvPolynomialFinDef R s m) : MvPolynomial (optionFinAdd s m) R :=
  ∑ b ∈ (aeval (eqGtImpMvPolynomial p R e) q).support, C ((aeval (eqGtImpMvPolynomial p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (powAddOneDefCommRing p) b) *
      ∏ v ∈ b.support, absNoneEqGtInl p R v ^ b v

omit [Fact p.Prime] in
private theorem eqGt_coeff_zero_eq2 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (eqGtAbs p x₀ y).coeff 0 = x₀ := by
  simp [eqGtAbs]

omit [Fact p.Prime] in
private theorem eqGt_coeff_add_one {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (eqGtAbs p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [eqGtAbs, h]

private theorem pow_coeff_zero_eq_coeff_zero_pow2 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem map_eqGt_eq_eqGt4 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : optionFinDef s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (eqGtOneEq p y n i) = eqGtOneEq p (fun v => g (y v)) n i := by
  simp [eqGtOneEq, FactPrimeFieldCharPZero.map_eqGt_eq_eqGt3]

omit [Fact p.Prime] in
private theorem leCoeff_eqAbs_eq_addOne_eq_zero_eqGt {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    LeCoeffMemAddMul (eqAbsOne (R := R) (addOneMul2 p (s := s) (m := m))) 0 m
      (eqGtAbs p (A := MvPolynomial (optionFinDef s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [eqGtAbs] using (eqAbsOne (R := R) (addOneMul2 p (s := s) (m := m))).one
  · simp only [eqGtAbs, WittVector.coeff_mk]
    split_ifs with h
    · refine monotone_eqAbs_eq2 _ (le_of_eq ?_) (mvPolynomial_mem_abs (R := R) (addOneMul2 p) (c, ⟨j,
        h⟩))
      simp only [addOneMul2]
      push_cast
      ring
    · exact zero_mem _

private theorem eqGt_mem_abs_addOne {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (optionFinDef s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    eqGtImpMvPolynomial p R e v ∈ abs2 (addOneMul2 p) (addOneMul p v : ℤ) := by
  have hm := monotone_eqAbs_eq2 (R := R) (addOneMul2 p (s := s) (m := m))
  have h : LeCoeffMemAddMul (eqAbsOne (R := R) (addOneMul2 p (s := s) (m := m))) 0 m
      (eqGtOneEq p (X : optionFinDef s m → MvPolynomial (optionFinDef s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [eqGtOneEq, add_zero] using
      LeCoeffMemAddMul.mul hm (LeCoeffMemAddMul.pow hm (leCoeff_eqAbs_eq_addOne_eq_zero_eqGt p none) _) (leCoeff_eqAbs_eq_addOne_eq_zero_eqGt p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [addOneMul]
  push_cast
  ring

private theorem pred_addOne_aeval_eqGt (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mvPolynomialFinDef R s m)
    (hq : Pred19 (addOneMul p) W q) : Pred19 (addOneMul2 p) W (aeval (eqGtImpMvPolynomial p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (optionFinDef s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (optionFinDef s m) R)).injective p
    rw [← mem_abs_iff_pred] at hq ⊢
    exact aeval_mem_abs _ _ _ (fun v => eqGt_mem_abs_addOne p e v) hq

omit [Fact p.Prime] in
private theorem weight_powAdd_le_weight {s m : ℕ} (b : optionFinDef s m →₀ ℕ) :
    Finsupp.weight (powAddOneDefCommRing p) b ≤ Finsupp.weight (addOneMul2 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, powAddOneDefCommRing, addOneMul2]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem mul_coeff_mem {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem aeval_eqGt_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : mvPolynomialFinDef R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : optionFinDef s m →₀ ℕ) :
    (aeval (eqGtImpMvPolynomial p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      eqGtImpMvPolynomial p R e v ∈ (MvPolynomial.map (σ := optionFinDef s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨eqGtImpMvPolynomial p K e v, by
      rw [eqGtImpMvPolynomial, eqGtImpMvPolynomial, ← WittVector.map_coeff, map_eqGt_eq_eqGt4]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact mul_coeff_mem V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem absNone_mem_abs_elimEq {R : Type} [CommRing R] {s m : ℕ} (v : optionFinDef s m) :
    absNoneEqGtInl p R v ∈ abs2 (elimEqGtPowEq p) ((2 * powAddOneDefCommRing p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotone_eqAbs_eq2 _ (Nat.cast_le.2 ?_)
      (mvPolynomial_mem_abs (R := R) (elimEqGtPowEq p) (Sum.inl (none, j.succ)))
    simp only [elimEqGtPowEq, powAddOneDefCommRing, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (eqAbsOne (R := R) (elimEqGtPowEq p (s := s) (m := m))).mul
      (ExplicitBounds2.pow_mem_mul (eqAbsOne (R := R) (elimEqGtPowEq p (s := s) (m := m)))
        (mvPolynomial_mem_abs (R := R) (elimEqGtPowEq p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvPolynomial_mem_abs (R := R) (elimEqGtPowEq p) (Sum.inl (some i, j.succ)))
    refine monotone_eqAbs_eq2 _ (le_of_eq ?_) h
    simp only [elimEqGtPowEq, powAddOneDefCommRing, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem pred_elimEq_mul_sumMem (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mvPolynomialFinDef R s m)
    (hq : Pred19 (addOneMul p) W q) : Pred19 (elimEqGtPowEq p) (2 * W) (sumMemAeval p R W e q) := by
  classical
  rw [← mem_abs_iff_pred]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (powAddOneDefCommRing p) b ≤ W :=
    (weight_powAdd_le_weight p b).trans (pred_addOne_aeval_eqGt p K e q hq b hb)
  have hG := prod_eq_gt_pow_mem_abs_weight (fun v => 2 * powAddOneDefCommRing p v) (elimEqGtPowEq p) (absNoneEqGtInl p R)
    (absNone_mem_abs_elimEq p) b
  rw [Finsupp.prod] at hG
  have h := (eqAbsOne (elimEqGtPowEq p)).mul ((eqAbsOne (elimEqGtPowEq p)).mul
    (mem_abs_eq_zero (elimEqGtPowEq p) ((aeval (eqGtImpMvPolynomial p R e) q).coeff b))
    (ExplicitBounds2.pow_mem_mul (eqAbsOne (elimEqGtPowEq p))
      (mvPolynomial_mem_abs (R := R) (elimEqGtPowEq p) (Sum.inl (none, 0) : optionFinAdd s m))
      (W - Finsupp.weight (powAddOneDefCommRing p) b))) hG
  refine monotone_eqAbs_eq2 (elimEqGtPowEq p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * powAddOneDefCommRing p v) b =
      2 * Finsupp.weight (powAddOneDefCommRing p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : elimEqGtPowEq p (Sum.inl (none, 0) : optionFinAdd s m) = 1 := by simp [elimEqGtPowEq]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have h6 : (Finsupp.weight (powAddOneDefCommRing p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem sumMem_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolynomialFinDef R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : optionFinAdd s m →₀ ℕ) : (sumMemAeval p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : optionFinAdd s m, (X v : MvPolynomial (optionFinAdd s m) R) ∈
      (MvPolynomial.map (σ := optionFinAdd s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : optionFinDef s m,
      absNoneEqGtInl p R v ∈ (MvPolynomial.map (σ := optionFinAdd s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [sumMemAeval, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact mul_coeff_mem V (aeval_eqGt_coeff_mem p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem eval₂_aeval_eqGt_eq {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : mvPolynomialFinDef R s m) (f : R →+* A) (y : optionFinDef s m → A) :
    eval₂ f y (aeval (eqGtImpMvPolynomial p R e) q) = eval₂ f (fun v =>
      (eqGtOneEq p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (optionFinDef s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (eqGtImpMvPolynomial p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, eqGtImpMvPolynomial]
  rw [← WittVector.map_coeff, map_eqGt_eq_eqGt4]
  simp

private theorem mul_pow_mul_pow_eq_mul {A : Type} [CommRing A] {x₀ x' u₀ a4 a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * a4 = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * a4) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem truncate_add_one_eqGt_one_eq_truncate {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (eqGtAbs p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [NSAux32.truncate_eq_truncate_iff_lt_coeff_eq]
  intro j hj
  rw [NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff]
  rcases j with _ | j
  · rw [eqGt_coeff_zero_eq2, pow_zero, pow_one, hc]
  · rw [eqGt_coeff_add_one p _ _ (by omega : j < m), hy]

private theorem eqGt_absNone_eq_gt {A : Type} [CommRing A] [CharP A p]
    (c3 : CommRingCharPWittVector p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (eqGtOneEq p (absNoneEqGtPow p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have t3 : WittVector.truncate (m + 1)
      (eqGtOneEq p (absNoneEqGtPow p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [eqGtOneEq, map_mul, map_pow,
      truncate_add_one_eqGt_one_eq_truncate p u a (fun j => absNoneEqGtPow p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      truncate_add_one_eqGt_one_eq_truncate p (u' i) (t i * a)
        (fun j => absNoneEqGtPow p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero_eq_coeff_zero_pow2, pow_coeff_zero_eq_coeff_zero_pow2] at h
  rw [NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.1 t3 n hn, ← mul_pow_mul_pow_eq_mul (hx i) ha (ht i) h0,
    ← c3 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff]

omit [Fact p.Prime] in
private theorem logValue_eq_inl_none {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : optionFinDef s m) :
    logValue p (m := m) u u' t (Sum.inl (none, 0)) ^ powAddOneDefCommRing p v *
        absNoneEqGtPow p u u' a (fun i => t i * a) v =
      eval₂ f (logValue p u u' t) (absNoneEqGtInl p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [absNoneEqGtInl, absNoneEqGtPow, powAddOneDefCommRing, eval₂_X, logValue, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [absNoneEqGtInl, absNoneEqGtPow, powAddOneDefCommRing, eval₂_mul, eval₂_pow, eval₂_X, logValue,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end Sec139

theorem commRing13 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    CommRingImpCommRing p K := by
  intro p _ K _ _ c3 x2 R _ _ s m W V q hV hW e
  refine ⟨sumMemAeval p R W e q, sumMem_coeff_mem p e q V hV, pred_elimEq_mul_sumMem p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := x2 R A (optionFinDef s m) (optionFinAdd s m) f.toRingHom (powAddOneDefCommRing p) W
    (aeval (eqGtImpMvPolynomial p R e) q) (absNoneEqGtPow p u u' a fun i => t i * a) (absNoneEqGtInl p R)
    (logValue p u u' t) (Sum.inl (none, 0))
    (fun b hb => (weight_powAdd_le_weight p b).trans (pred_addOne_aeval_eqGt p K e q hW b hb))
    (logValue_eq_inl_none p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [eval₂_aeval_eqGt_eq]
  congr 2
  funext v
  rw [eqGt_absNone_eq_gt p c3 e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end ExplicitBounds2.NSEq

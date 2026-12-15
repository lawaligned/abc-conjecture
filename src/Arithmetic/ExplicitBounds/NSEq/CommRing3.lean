import Arithmetic.ExplicitBounds.NSEq.LogValue
import Support.NSAux.NSEqGtEq.TruncateAddOnePowEqTruncateAdd
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.MapEqGtEqEqGt

noncomputable section

namespace ExplicitBounds2.NSEq

open MvPolynomial NSAux32 CoreLib.JetTheory.Jet

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem map_eqGt_eq_eqGt {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (eqGtAbs p x₀ y) = eqGtAbs p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [eqGtAbs]
  · simp only [WittVector.map_coeff, eqGtAbs, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem coeff_eq_coeff2 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem truncate_add_one_eqGt {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (eqGtAbs p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [eqGtAbs, h0]
  · simp [eqGtAbs, show k < m by omega, hy]

variable (p)

private theorem mul_mod_pow_toNat (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have h6 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ h6.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def eqGtOneFin (i : Fin s) : WittVector p (MvPolynomial (optionFinAdd s m) L) :=
  eqGtAbs p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def eqGtInlNone : WittVector p (MvPolynomial (optionFinAdd s m) L) :=
  eqGtAbs p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def oneEqEqGt (i₀ : Fin s) (e' : ℕ) (actOnTheoremStruct : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (optionFinAdd s m) L :=
  if v.1 = i₀ then (eqGtInlNone p L * eqGtOneFin p L i₀ ^ e').coeff (v.2 + 1)
  else
    (eqGtOneFin p L v.1 * (eqGtOneFin p L i₀ ^ e') ^ (p ^ m - actOnTheoremStruct v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def eqAbsMul (w : σ → ℕ) : RFiltration (MvPolynomial σ R) where
  F r := abs2 w (2 * r)
  one := by
    rw [mul_zero]
    exact (eqAbsOne (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ abs2 w (2 * (x + y))
    rw [mul_add]
    exact (eqAbsOne (R := R) w).mul ha hb

private theorem monotone_eqAbs_eq (w : σ → ℕ) :
    Monotone (eqAbsMul (R := R) w).F := fun _ _ h =>
  monotone_eqAbs_eq2 (R := R) w (by omega)

private theorem map_mem_abs {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ abs2 w x) : map g P ∈ abs2 w x :=
  (mem_abs_iff_mem w).2 fun b hb => (mem_abs_iff_mem w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem leCoeff_eqAbs_eq_elimEq (i : Fin s) :
    LeCoeffMemAddMul (eqAbsMul (R := L) (elimEqGtPowEq p (s := s) (m := m))) 0 m
      (eqGtOneFin p L i) := by
  rintro (_ | j) hj
  · simp only [eqGtOneFin, eqGtAbs, WittVector.coeff_mk]
    exact (eqAbsOne (R := L) _).one
  · simp only [eqGtOneFin, eqGtAbs, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine monotone_eqAbs_eq2 _ ?_ ((eqAbsOne _).mul
      (ExplicitBounds2.pow_mem_mul (eqAbsOne _) (mvPolynomial_mem_abs _ (Sum.inr i)) _) (mvPolynomial_mem_abs _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [elimEqGtPowEq, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem leCoeff_eqAbs_eq_elimEq_eq_one_eqGt :
    LeCoeffMemMulPow (eqAbsOne (R := L) (elimEqGtPowEq p (s := s) (m := m))) 1 m (eqGtInlNone p L) := by
  rintro (_ | j) hj <;>
  · simp only [eqGtInlNone, eqGtAbs, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact monotone_eqAbs_eq2 _ (le_of_eq (by simp [elimEqGtPowEq])) (mvPolynomial_mem_abs _ _)

private theorem oneEq_actOn_mem_abs [CharP (MvPolynomial (optionFinAdd s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (actOnTheoremStruct : Fin s → ℕ) (v : Fin s × Fin m) :
    oneEqEqGt p L i₀ e' actOnTheoremStruct v ∈
      abs2 (elimEqGtPowEq p (s := s) (m := m)) (3 * addOneMul p v : ℕ) := by
  have hmono := monotone_eqAbs_eq (R := L) (elimEqGtPowEq p (s := s) (m := m))
  have hε := LeCoeffMemAddMul.pow hmono (leCoeff_eqAbs_eq_elimEq p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have fn94 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold oneEqEqGt
  split_ifs
  · have h8 : LeCoeffMemMulPow (eqAbsOne (R := L) (elimEqGtPowEq p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (eqGtOneFin p L i₀ ^ e') := fun j hj => by
      have h1 := LeCoeffMemAddMul.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        LeCoeffMemAddMul (eqAbsMul (R := L) (elimEqGtPowEq p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact monotone_eqAbs_eq2 _ (le_of_eq (by push_cast; ring)) h1
    refine monotone_eqAbs_eq2 _ ?_ (LeCoeffMemMulPow.mul
        (fun j hj => leCoeff_eqAbs_eq_elimEq_eq_one_eqGt p L j (hj.trans hk)) h8
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [addOneMul]
    push_cast
    nlinarith [mul_nonneg fn94 hq]
  · have h1 := LeCoeffMemAddMul.mul hmono (leCoeff_eqAbs_eq_elimEq p L v.1)
      (LeCoeffMemAddMul.pow hmono hε (p ^ m - actOnTheoremStruct v.1)) ((v.2 : ℕ) + 1) hk
    refine monotone_eqAbs_eq2 _ ?_ h1
    simp only [addOneMul]
    push_cast
    nlinarith [mul_nonneg fn94 hq]

end Weights

theorem commRing19 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    CommRingImpCommRingImpCommRing p K := by
  intro p _ K _ _ x2 x3 R _ _ s m W V q hqV hqW e i₀ N he x4
  have h8 := FactPrimeFieldCharPZero.pred_addOne_imp_pred p K s m R e i₀ q
  have p3 : Pred19 (addOneMul p) W (aevalEqGtEqGtEq p R m e i₀ q) := h8.1 W hqW
  have h9 : ∀ b, (aevalEqGtEqGtEq p R m e i₀ q).coeff b ∈ V := h8.2.1 V hqV
  have p4 : Pred19 (oneEqPowOne p i₀) (min N W) (aevalEqGtEqGtEq p R m e i₀ q) := fun b hb => by
    refine le_min (x4 b hb) (le_trans ?_ (p3 b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold oneEqPowOne addOneMul
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set actOnTheoremStruct : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', x5⟩ := mul_mod_pow_toNat p m he
  have : CharP (MvPolynomial (optionFinAdd s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (optionFinAdd s m) R :=
    fun v => map (algebraMap K R) (oneEqEqGt p K i₀ e' actOnTheoremStruct v) with hG
  refine ⟨∑ b ∈ (aevalEqGtEqGtEq p R m e i₀ q).support, C ((aevalEqGtEqGtEq p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : optionFinAdd s m) ^ (min N W - Finsupp.weight (oneEqPowOne p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have arg18 : C ((aevalEqGtEqGtEq p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : optionFinAdd s m) ^ (min N W - Finsupp.weight (oneEqPowOne p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((aevalEqGtEqGtEq p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (oneEqPowOne p i₀) b) *
            ∏ v ∈ b.support, oneEqEqGt p K i₀ e' actOnTheoremStruct v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [arg18, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (h9 b)
  ·
    rw [← mem_abs_iff_pred]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have x6 := prod_eq_gt_pow_mem_abs_weight (fun v => 3 * addOneMul p v) (elimEqGtPowEq p) G
      (fun v => map_mem_abs _ _ (oneEq_actOn_mem_abs p K i₀ e' actOnTheoremStruct v)) b
    have hX := ExplicitBounds2.pow_mem_mul (eqAbsOne (R := R) (elimEqGtPowEq p))
      (mvPolynomial_mem_abs (R := R) (elimEqGtPowEq p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (oneEqPowOne p i₀) b)
    refine monotone_eqAbs_eq2 _ ?_ ((eqAbsOne _).mul ((eqAbsOne _).mul
      (mem_abs_eq_zero _ ((aevalEqGtEqGtEq p R m e i₀ q).coeff b)) hX) x6)
    have h2 := p3 b hb
    have h3 : min N W - Finsupp.weight (oneEqPowOne p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * addOneMul p v) b =
        3 * Finsupp.weight (addOneMul p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show elimEqGtPowEq p (Sum.inl (none, 0) : optionFinAdd s m) = 1 by simp [elimEqGtPowEq]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have h10 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have h6 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, actOnTheoremStruct i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) h6
      have h2 := Int.emod_nonneg (e i) h6.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (optionFinAdd s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (logValue p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have h11 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_mul_coeff_eq_pow_mul_coeff, pow_zero, pow_one, h10]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [NSEqGtEq3.pow_coeff_zero_eq, h11, one_pow]
    have h14 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_mul_coeff_eq_pow_mul_coeff, pow_zero, pow_one, mul_comm, ha]
    have h15 : logValue p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [logValue]
    have h16 : WittVector.truncate (m + 1) (WittVector.map φ (eqGtInlNone p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [eqGtInlNone, map_eqGt_eq_eqGt]
      exact truncate_add_one_eqGt _ _ u (by simp [hφ, logValue]) fun j => by
        simp [hφ, logValue]
    have h17 : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (eqGtOneFin p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [eqGtOneFin, map_eqGt_eq_eqGt]
      refine truncate_add_one_eqGt _ _ (n i) (by rw [h11, map_one]) fun j => ?_
      rw [hn, teichmuller_mul_coeff_eq_pow_mul_coeff]
      simp [hφ, logValue]
    have h18 : ∀ v : Fin s × Fin m, φ (oneEqEqGt p K i₀ e' actOnTheoremStruct v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - actOnTheoremStruct v.1)).coeff (v.2 + 1) := fun v => by
      unfold oneEqEqGt
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine coeff_eq_coeff2 ?_ v.2.isLt
        simp only [map_mul, map_pow, h16, h17]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (oneEqEqGt p K i₀ e' actOnTheoremStruct v)
      else φ (oneEqEqGt p K i₀ e' actOnTheoremStruct v) with hy
    have h19 : ∀ v, logValue p (m := m) u u' t (Sum.inl (none, 0)) ^ oneEqPowOne p i₀ v * y v =
        eval₂ f.toRingHom (logValue p u u' t) (G v) := fun v => by
      simp only [hG, hy, h15, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, oneEqPowOne, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, oneEqPowOne, pow_zero, one_mul]
        rfl
    have hH := x3 R A (Fin s × Fin m) (optionFinAdd s m) f.toRingHom (oneEqPowOne p i₀) (min N W)
      (aevalEqGtEqGtEq p R m e i₀ q) y G (logValue p u u' t) (Sum.inl (none, 0)) p4 h19
    rw [h15] at hH
    have h20 : eval₂ f.toRingHom y (aevalEqGtEqGtEq p R m e i₀ q) = _ :=
      h8.2.2 A f.toRingHom y
    rw [← hH, h20]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (eqGtAbs p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_add_one_eqGt _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h14, hε0, one_mul]
      · simp only [hy, h18, ↓reduceIte, mul_assoc, teichmuller_mul_coeff_eq_pow_mul_coeff]
    have h22 : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (eqGtAbs p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - actOnTheoremStruct i')) := fun i' hi' => by
      refine truncate_add_one_eqGt _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h11, NSEqGtEq3.pow_coeff_zero_eq, hε0, one_pow, one_mul]
      · simp only [hy, h18, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((eqGtAbs p 1 fun j' => y (i₀, j')) ^ actOnTheoremStruct i *
          (if i = i₀ then 1 else eqGtAbs p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ actOnTheoremStruct i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, NSEqGtEq3.truncate_add_one_pow_eq_truncate_add (h11 i) (e' * actOnTheoremStruct i), x5,
          ← NSEqGtEq3.truncate_add_one_pow_eq_truncate_add (h11 i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, h22 i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ actOnTheoremStruct i *
              (n i * (n i₀ ^ e') ^ (p ^ m - actOnTheoremStruct i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ actOnTheoremStruct i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), truncate_add_one_pow hε0, mul_one]
    have hN := x2 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_mul_coeff_eq_pow_mul_coeff, WittVector.mul_coeff_zero, teichmuller_mul_coeff_eq_pow_mul_coeff, NSEqGtEq3.pow_coeff_zero_eq, h14]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * h10 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [teichmuller_mul_coeff_eq_pow_mul_coeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ actOnTheoremStruct i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (coeff_eq_coeff2 hT hk).symm

end ExplicitBounds2.NSEq

import Arithmetic.V.NSExistsFiniteImp.ExistsFiniteImpFamEq

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace ExistsFiniteImpFamEq
open _root_.NumberField Matrix Function

theorem elimAbs_some_eq_padicNorm (q : Nat.Primes) (x : ℚ) : NSFieldCharZero2.elimAbsEq (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem elimAbs_mul_eq_elimAbs (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) (w : Option Nat.Primes) (x y : ℚ) :
    NSFieldCharZero2.elimAbsEq w (x * y) = NSFieldCharZero2.elimAbsEq w x * NSFieldCharZero2.elimAbsEq w y := by
  rw [← field133.1, ← field133.1, ← field133.1, map_mul]

theorem zero_lt_elimAbs (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < NSFieldCharZero2.elimAbsEq w x := by
  rw [← field133.1]
  exact AbsoluteValue.pos _ hx

theorem support_primes_eq_gt2 (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (NSFieldCharZero2.elimAbsEq (some q) x)).Finite :=
  (field133.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem support_primes_eq_gt_log_elimAbs_some (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (NSFieldCharZero2.elimAbsEq (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (NSFieldCharZero2.elimAbsEq (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, elimAbs_some_eq_padicNorm]
    · exact support_primes_eq_gt2 field133 h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem sum_primes_log_elimAbs (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (NSFieldCharZero2.elimAbsEq (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (field133.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (NSFieldCharZero2.elimAbsEq w x)) (support_primes_eq_gt2 field133 hx)] at h
  have h0 : NSFieldCharZero2.elimAbsEq none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def logElimAbsSome {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (NSFieldCharZero2.elimAbsEq (some q) (j (J q))) - if ∃ k, NSFieldCharZero2.elimAbsEq (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem sumInfinite_eq_gt_eq {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = NSFieldCharZero2.elimAbsEq (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    Arithmetic2.V.sumInfinitePlaceMult j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        logElimAbsSome j u J q := by
  classical
  unfold Arithmetic2.V.sumInfinitePlaceMult logElimAbsSome
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def rangeNatAbsMul (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def prodMemRangeNat (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ rangeNatAbsMul M x, q

theorem prime_and_not_dvd {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ rangeNatAbsMul M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem mem_rangeNat {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ rangeNatAbsMul M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem zero_lt_prodMem (M : ℕ) (x : ℚ) : 0 < prodMemRangeNat M x :=
  Finset.prod_pos fun _ hq => (prime_and_not_dvd hq).1.pos

theorem mem_rangeNat2 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ prodMemRangeNat M x) :
    q ∈ rangeNatAbsMul M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (prime_and_not_dvd hp).1).1 hqp]

theorem padicNorm_prodMem_eq_inv {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ rangeNatAbsMul M x) :
    padicNorm q (prodMemRangeNat M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (prime_and_not_dvd h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (rangeNatAbsMul M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (prime_and_not_dvd (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [prodMemRangeNat, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem padicNorm_div_prodMem_le {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / prodMemRangeNat M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ rangeNatAbsMul M x
  · have h := prime_and_not_dvd hS
    rw [padicNorm_prodMem_eq_inv hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ prodMemRangeNat M x := fun h => hS (mem_rangeNat2 hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem padicNorm_le_inv {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem ne_zero_and_eq {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, def2 μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have h6 : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, x2, h10, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, h10, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => x2 (e k).2
    choose I hI using hmem
    have h11 : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h11)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h6)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem ne_and_eq_and {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (of_exists10 : (Fin s → ℚ) → Fin C) (h : ∀ I, def2 μ I = 0) :
    ∃ v v', v ≠ v' ∧ of_exists10 v = of_exists10 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      PrimeImpPadicNorm M f μ (v - v') := by
  obtain ⟨v₀, hv₀, h10⟩ := ne_zero_and_eq μ h
  obtain ⟨t, t', x2, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => of_exists10 (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => x2 (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, h10, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, h10, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def eqGtTheoremImpFin {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem eqGt_det_eq_def {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (eqGtTheoremImpFin μ I).det = def2 μ I := rfl

theorem aux210 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : def2 μ I₀ ≠ 0)
    (hmax : ∀ I, |def2 μ I| ≤ |def2 μ I₀|) (φ : Φ) (k : Fin s) :
    |((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (eqGtTheoremImpFin μ I₀).updateCol k (μ φ) = eqGtTheoremImpFin μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [eqGtTheoremImpFin]
    · simp [eqGtTheoremImpFin, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) k = def2 μ (Function.update I₀ k φ) / def2 μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, eqGt_det_eq_def, eqGt_det_eq_def,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem eqGt_inv_mul_eq {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : def2 μ I₀ ≠ 0) (k : Fin s) :
    (eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = eqGtTheoremImpFin μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [eqGtTheoremImpFin, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (eqGtTheoremImpFin μ I₀)
    (by rw [eqGt_det_eq_def]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem def_eq_gt_mul {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    def2 (fun φ a => r φ * ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((def2 μ I₀)⁻¹ * def2 μ J) := by
  have tendstoAtTop : (Matrix.of fun a k => ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (eqGtTheoremImpFin μ I₀)⁻¹ * eqGtTheoremImpFin μ J := by
    ext a k
    simp [eqGtTheoremImpFin, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [def2, h1, tendstoAtTop, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, eqGt_det_eq_def,
    eqGt_det_eq_def]


theorem log_elimAbs_some_def (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : def2 μ I₀ ≠ 0)
    (hν : ∀ J, def2 ν J = (∏ k, ((prodMemRangeNat M (f (J k)) : ℚ) / D)) *
        ((def2 μ I₀)⁻¹ * def2 μ J))
    (J : Nat.Primes → Fin s → Φ) (tendstoAtTop : ∀ q, def2 ν (J q) ≠ 0) (h8 : ∀ q, def2 μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (NSFieldCharZero2.elimAbsEq (some q) (def2 ν (J q))) ≤
      logElimAbsSome (def2 μ) (fun I k => f (I k)) J q + -Real.log
          (NSFieldCharZero2.elimAbsEq (some q) ((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h9 : (M : ℚ) * (D : ℚ) ^ s * def2 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have h10 : 0 < M * ∏ k, prodMemRangeNat M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => zero_lt_prodMem _ _)
  have hP0 : ((M * ∏ k, prodMemRangeNat M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h10.ne'
  have fn99 : def2 ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀) =
      ((M * ∏ k, prodMemRangeNat M (f (J q k)) : ℕ) : ℚ) * def2 μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (NSFieldCharZero2.elimAbsEq (some q)) fn99
  rw [elimAbs_mul_eq_elimAbs field133 (some q) (def2 ν (J q)), elimAbs_mul_eq_elimAbs field133 (some q) _ (def2 μ (J q))] at habs
  have ha := zero_lt_elimAbs field133 (some q) (tendstoAtTop q)
  have hx := zero_lt_elimAbs field133 (some q) h9
  have hb := zero_lt_elimAbs field133 (some q) (h8 q)
  have hp := zero_lt_elimAbs field133 (some q) hP0
  have h11 := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at h11
  have l2 : Real.log (NSFieldCharZero2.elimAbsEq (some q) ((M * ∏ k, prodMemRangeNat M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (NSFieldCharZero2.elimAbsEq (some q) (def2 μ (J q))) ≤ logElimAbsSome (def2 μ)
          (fun I k => f (I k)) J q := by
    unfold logElimAbsSome
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, prodMemRangeNat M (f (J q k)) := by
        by_cases h14 : (q : ℕ) ∣ M
        · exact h14.mul_right _
        · have hmem : (q : ℕ) ∈ rangeNatAbsMul M (f (J q k)) :=
            mem_rangeNat (hf _) hq h14 (fun h1 => hk (by rw [elimAbs_some_eq_padicNorm, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ prodMemRangeNat M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => prodMemRangeNat M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := padicNorm_le_inv hq hdvd
      have h3 : Real.log (NSFieldCharZero2.elimAbsEq (some q) ((M * ∏ k, prodMemRangeNat M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [elimAbs_some_eq_padicNorm]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (NSFieldCharZero2.elimAbsEq (some q)
        ((M * ∏ k, prodMemRangeNat M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [elimAbs_some_eq_padicNorm]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem sum_log_elimAbs_some (field133 : NSFieldCharZero2.NSFamEqElim.FamEqElimAbs) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = NSFieldCharZero2.elimAbsEq (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : def2 μ I₀ ≠ 0)
    (hν : ∀ J, def2 ν J = (∏ k, ((prodMemRangeNat M (f (J k)) : ℚ) / D)) *
        ((def2 μ I₀)⁻¹ * def2 μ J))
    {V : ℝ} (hV : InfinitePlaceImpFin f μ V) (J : Nat.Primes → Fin s → Φ) (tendstoAtTop : ∀ q, def2 ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (NSFieldCharZero2.elimAbsEq (some q) (def2 ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have h8 : ∀ q, def2 μ (J q) ≠ 0 := fun q h0 => tendstoAtTop q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h9 : (M : ℚ) * (D : ℚ) ^ s * def2 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (sumInfinite_eq_gt_eq e he (def2 μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => h8 (e w))
  have h10 : (support fun q => logElimAbsSome (def2 μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (NSFieldCharZero2.elimAbsEq (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => support_primes_eq_gt_log_elimAbs_some field133 (fun β => f (β k)) J
    refine ((support_primes_eq_gt_log_elimAbs_some field133 (def2 μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, NSFieldCharZero2.elimAbsEq (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (zero_lt_elimAbs field133 _ (hf _)) (hno.2 k)
    exact hq (by simp only [logElimAbsSome, if_neg hk, hno.1, sub_zero])
  have h11 : (support fun q : Nat.Primes => -Real.log
      (NSFieldCharZero2.elimAbsEq (some q) ((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀))).Finite :=
    (support_primes_eq_gt2 field133 h9).subset fun q hq => by simpa [mem_support] using hq
  have h14 : Real.log |(((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(def2 μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(def2 μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (NSFieldCharZero2.elimAbsEq (some q) (def2 ν (J q)))
      ≤ ∑ᶠ q, (logElimAbsSome (def2 μ) (fun I k => f (I k)) J q +
          -Real.log (NSFieldCharZero2.elimAbsEq (some q) ((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => log_elimAbs_some_def field133 f hf μ ν hM hD I₀ hm hν J tendstoAtTop h8 q
        · exact support_primes_eq_gt_log_elimAbs_some field133 (def2 ν) J
        · exact (h10.union h11).subset (support_add _ _)
    _ = ∑ᶠ q, logElimAbsSome (def2 μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (NSFieldCharZero2.elimAbsEq (some q) ((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀)) := by
        apply finsum_add_distrib
        · exact h10
        · exact h11
    _ = ∑ᶠ q, logElimAbsSome (def2 μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * def2 μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, sum_primes_log_elimAbs field133 h9, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [h14]
        linarith

end ExplicitBounds2.CountingFieldsBounds2.ExistsFiniteImpFamEq

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
open Matrix ExistsFiniteImpFamEq

theorem existsFinite3 : ExistsFiniteImpFamEq := by
  classical
  intro fn268 field133 dual s Φ _ f μ V M ρ C of_exists10 hf hM hV hC
  by_cases h10 : ∀ I, def2 μ I = 0
  · exact ne_and_eq_and f μ M ρ C of_exists10 h10
  push_neg at h10
  obtain ⟨I₁, hI₁⟩ := h10
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |def2 μ I|
  have hm : def2 μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := fn268
  set D : ℕ := ∏ φ, prodMemRangeNat M (f φ) with hD
  have h11 : 0 < D := Finset.prod_pos fun φ _ => zero_lt_prodMem _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast h11.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (prodMemRangeNat M (f φ) : ℚ) / D *
      ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have h14 : ∀ J, def2 ν J = (∏ k, ((prodMemRangeNat M (f (J k)) : ℚ) / D)) *
      ((def2 μ I₀)⁻¹ * def2 μ J) :=
    fun J => def_eq_gt_mul μ I₀ (fun φ => (prodMemRangeNat M (f φ) : ℚ) / D) J
  have h6 : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (prodMemRangeNat M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (zero_lt_prodMem _ _).ne'
    have hdvd : prodMemRangeNat M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => prodMemRangeNat M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / prodMemRangeNat M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, eqGt_inv_mul_eq μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', x2⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) h6
    fun J tendstoAtTop => sum_log_elimAbs_some field133 e he f hf μ ν hM h11 I₀ hm h14 hV J tendstoAtTop
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have h15 : ∀ y φ, (w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h16 : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast h11) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log h16]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC h16
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', x3, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), of_exists10 (w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹))) hcard
  have h17 : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have h18 : of_exists10 (w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹) = of_exists10 (w y' ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have h19 : ∀ y k, (w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [h15, eqGt_inv_mul_eq μ hm, dotProduct_single, mul_one]
  have h20 : ∀ y φ, |(w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [h15, dotProduct]
    calc |∑ k, w y k * ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast h11)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((eqGtTheoremImpFin μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (aux210 μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹, w y' ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹,
    fun heq => x3 (funext fun k => Fin.ext ?_), h18, fun φ => ⟨h20 y φ, h20 y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [h19, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := x2 _ _ h17 φ
    have hc0 : (prodMemRangeNat M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (zero_lt_prodMem _ _).ne'
    have heq : (w y ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹ - w y' ᵥ* (eqGtTheoremImpFin μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / prodMemRangeNat M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, h15, h15, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact padicNorm_div_prodMem_le hq t

end ExplicitBounds2.CountingFieldsBounds2

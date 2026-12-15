import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField
import Arithmetic.ExplicitBounds.NSEqAbsNorm.SumMaxZeroEq
import Arithmetic.ExplicitBounds.NSFieldNumber.FieldNumber
import Arithmetic.ExplicitBounds.NSEqAbsNorm.FieldNumber
import Arithmetic.ExplicitBounds.NSDecidableEqCls.MvPolynomialFinBool

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open NumberField IsDedekindDomain NS393.NSAddLePow
  NS393.NSEqAbsNorm

namespace FieldNumberImpFieldNumber4

open NSAddEqAdd4

theorem eq193 {F : Type} [Field F] [NumberField F] {P : NSEq.heightOneSpectrumSectionVariable F} {q q' : ℕ} (h
    : NSEq.LiesOver2 P q)
    (h' : NSEq.LiesOver2 P q') :
    q = q' := by
  by_contra h6
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 h6)
  obtain ⟨u, u', h10⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← h10]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem primes_abs_exists_heightOne (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : NSEq.heightOneSpectrumSectionVariable F, NSEq.LiesOver2 P q ∧ NSEq.subLogValuation P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | NSEq.LiesOver2 P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (eq193 hq hq')
  · rintro q ⟨P, hP, h6⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro x2
    apply h6
    rw [NSEqAbsNorm.NSPowMem.subLog_eq_subLog P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem valuation_eq_one5 {L : Type} [Field L] [NumberField L] {y : L} {w :
    NSEq.heightOneSpectrumSectionVariable L}
    {q : Nat.Primes}
    (hw : NSEq.LiesOver2 w q) (hq : q ∉ NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2 y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← NSEqAbsNorm.NSAbsExistsLies.comapMap_valuation_eq_valuation]
  by_contra h
  exact hq ⟨NSEqAbsNorm.NSAbsExistsLies.comapMapRingEquivToRingEquiv g w, NSEqAbsNorm.NSAbsExistsLies.liesOver2_comapMap g hw,
      h⟩

theorem eqGt_eq_gt_algHom {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (eqGtDefClassicalValuationField x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (eqGtDefClassicalValuationField x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem classicalValuation_eq_valuation_eq {F : Type} [Field F] [NumberField F] (P : NSEq.heightOneSpectrumSectionVariable F) (q : ℕ) (x₀ :
    F) :
    classicalValuationEq P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (NSEq.subLogValuation P (q : F) : ℝ) else 1 := by
  unfold classicalValuationEq
  split_ifs <;> rfl

theorem sum_div_card_le {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem log_mul_pow_le {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h10 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem padicValNat_factorial_le {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem mul_one_add_mul_add {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (h8 : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h10 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have h11 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast h8
    linarith
  have fn94 : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padicValNat_factorial_le hq d
  have hK := log_mul_pow_le hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← h10]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h9 : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' h11 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul fn94 h11 hlq.le (by linarith)
  have h14 : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have h15 : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul h14 t2 (mul_nonneg h9 hlq.le) (by positivity)
  have h16 : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul h14 hK hK0 (by positivity)
  have h17 : (1 : ℝ) ≤ d * d := by nlinarith
  have h18 : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left h17 (by positivity)
      _ = d ^ 4 := by ring
  have h19 : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem mul_add_one_mul_pow_add {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (addFactorialPow d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h10 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h11 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := log_mul_pow_le hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have s3 : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have h14 : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have h15 : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have h16 : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine s3.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have h17 : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have h18 : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left h17 5
    have h19 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have h20 : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold addFactorialPow
  exact_mod_cast key

end FieldNumberImpFieldNumber4

open FieldNumberImpFieldNumber4 NSAddEqAdd4 in
theorem fieldNumber66 : FieldNumberImpFieldNumber4 := by
  intro x2 hSM h10 x3 x4 x5 hCA h11 x6 x7 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli x8 hsym
  have f3 : FinrankEqAnd d s e x₀ v x V := ⟨hd, hx0, hx1, hli, x8, hsym⟩
  have h14 : 1 ≤ d := hd ▸ Module.finrank_pos
  have h15 : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := x2 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := x8 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (eqGtDefClassicalValuationField x₀ (fun a => σ (A a)) v).det
  have h16 : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have h17 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (eqGtDefClassicalValuationField x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [h10 F L d s x₀ (ψ g) C v]
    exact congrArg _ (eqGt_eq_gt_algHom x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have h18 : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 h16
  have h19 : ∀ g, (eqGtDefClassicalValuationField x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (eqGtDefClassicalValuationField x₀ (ψ g) v).det = g M from eqGt_eq_gt_algHom x₀ (fun a => σ (A a)) v g]
    exact h18 g
  have h20 : ∀ q : Nat.Primes, ∃ w : NSEq.heightOneSpectrumSectionVariable L, NSEq.LiesOver2 w q :=
      fun q => NSEqAbsNorm.NSAbsExistsLies.aux113 q.2
  choose w hw using h20
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have x9 :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          NSEqAbsNorm.NSAbsExistsLies.aux467 (ψ g a) (hw q)
  choose P hP using x9
  have h22 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2 (σ (A a) x₀) ∪
      NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2
          (1 - σ (A a) x₀)) ∪ NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2 M ∪
      {q : Nat.Primes | ∃ Q : NSEq.heightOneSpectrumSectionVariable F, NSEq.LiesOver2 Q q ∧ NSEq.subLogValuation
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (NSEqAbsNorm.NSAbsExistsLies.absExists_finite (h22 a)).union
            (NSEqAbsNorm.NSAbsExistsLies.absExists_finite (hσ1 a))).union
      (NSEqAbsNorm.NSAbsExistsLies.absExists_finite h16)).union (primes_abs_exists_heightOne F)
  obtain ⟨S, x10⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2 (σ (A a) x₀) ∧
      q ∉ NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2 (1 - σ (A a) x₀)) ∧ q ∉
          NSEqAbsNorm.NSAbsExistsLies.absExistsLiesOver2 M ∧ ∀ Q : NSEq.heightOneSpectrumSectionVariable F,
              NSEq.LiesOver2 Q q →
          NSEq.subLogValuation Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (x10 ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (x10 ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have h24 := fun q : Nat.Primes => NS393.NSFieldNumber.fieldNumber55 L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨valuation_eq_one5 (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact valuation_eq_one5 (hw q) ((hoff q hq).2.1 a).2 g
  let f4 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, NSEq.maxZeroAdd (NSEq.divDefValuationLe (w q) q) (g (σ (A a) x₀))
  let fn97 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, classicalValuationEq (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let field53 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => NSEq.divDefValuationLe (w q) q (g M)
  let existsMemAndBot : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, NSEq.maxZeroAdd (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let m768693 : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, ExistsZeroLe q x ((C * V) a)) → f4 q g - fn97 q g - field53 q g ≤ padicValRat q C.det := by
    intro q g C hC x11
    have hb : f4 q g - fn97 q g ≤ NSEq.divDefValuationLe (w q) q (eqGtDefClassicalValuationField x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := x3 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C f3 (hw q) hq (hP q g)
            (h19 g) hC x11
        simp only [fn97, ite_eq_left hq, f4, ← Finset.sum_sub_distrib]
        exact this
      · have := x4 F L ι d s e x₀ v x V (ψ g) (w q) q C f3 (hw q) (h19 g) hC x11
        simp only [fn97, ite_eq_right hq, f4]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [h17, (h24 q).2.1 _ _ hC' (h18 g), (h24 q).1 _ hC] at hb
    simp only [field53]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      existsMemAndBot g - K - m768693 g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC x12
    have := x5 F L ι d s e x₀ v x V (ψ g) τ C f3 (h19 g) hC x12
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (h18 g))
    rw [h17, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [existsMemAndBot, m768693]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (f4 q g - fn97 q g - field53 q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (existsMemAndBot g - K - m768693 g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q x11 => ?_, fun x12 => ?_⟩⟩
  rotate_left
  · by_cases h25 : q ∈ S
    · simp only [o, ite_eq_left h25]
      exact sum_div_card_le _ fun g => hloc q g C hC x11
    · simp only [o, ite_eq_right h25]
      have h := hloc q 1 C hC x11
      obtain ⟨h8, -, hMq, x13⟩ := hoff q h25
      have hc : f4 q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q h25 1 a
        have h0 := ((h24 q).2.2 _ ((map_ne_zero _).2 (h22 a))).2.1 hu.1
        have h1 := ((h24 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [NSEq.maxZeroAdd, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : fn97 q 1 = 0 := by
        simp only [fn97, ite_eq_left h8]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have l2 : NSEq.LiesOver2 (P q 1 a) q := ⟨q.2,
            (NSEqAbsNorm.NSAbsExistsLies.valuation_lt_one_iff_mem_asIdeal _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (NSEqAbsNorm.NSAbsExistsLies.valuation_lt_one_iff_mem_asIdeal _ q).2 (hw q).2))⟩
        have h9 : (P q 1 a).valuation F x₀ = 1 :=
            (NSEqAbsNorm.NSAbsExistsLies.valuation_eq_one_iff_valuation_eq_one hPa hx0).2 (hunit q h25 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (NSEqAbsNorm.NSAbsExistsLies.valuation_eq_one_iff_valuation_eq_one hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q h25 1 a).2
        rw [classicalValuation_eq_valuation_eq, ite_eq_left ⟨h9, hv1⟩, x13 _ l2]
        simp
      have hm : field53 q 1 = 0 := by
        simp only [field53, AlgEquiv.one_apply]
        exact NSEqAbsNorm.NSAbsExistsLies.divDef_eq_zero (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact sum_div_card_le _ fun g => hinf g C hC x12
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        NSEqAbsNorm.NSAddEqAdd4.fn20 S
            (fun q g => f4 q g - fn97 q g - field53 q g) (fun g => existsMemAndBot g - K - m768693 g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [NSEqAbsNorm.NSAddEqAdd4.fn20, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : NSEqAbsNorm.NSAddEqAdd4.fn20 S
        (fun q g => f4 q g - fn97 q g - field53 q g) (fun g => existsMemAndBot g - K - m768693 g) =
        NSEqAbsNorm.NSAddEqAdd4.fn20 S f4 existsMemAndBot - ∑ q ∈ S, ∑ g, fn97 q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          NSEqAbsNorm.NSAddEqAdd4.fn20 S field53 m768693 := by
      simp only [NSEqAbsNorm.NSAddEqAdd4.fn20, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((AbcStatement2.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        NSEqAbsNorm.NSAddEqAdd4.fn20 S f4 existsMemAndBot := by
      have he : NSEqAbsNorm.NSAddEqAdd4.fn20 S f4 existsMemAndBot = ∑ a,
          NSEqAbsNorm.NSAddEqAdd4.fn20 S
              (fun q g => NSEq.maxZeroAdd (NSEq.divDefValuationLe (w q) q) (g (σ (A a) x₀)))
          (fun g => NSEq.maxZeroAdd (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← NSEqAbsNorm.NSAddEqAdd4.sum_mem_sum_mem_eq_sum_mem S Finset.univ
            (fun a q g => NSEq.maxZeroAdd (NSEq.divDefValuationLe (w q) q) (g (σ (A a) x₀)))
          (fun a g => NSEq.maxZeroAdd (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [f4, Finset.sum_apply]
        · funext g
          simp [existsMemAndBot, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (AbcStatement2.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          NSEqAbsNorm.NSAddEqAdd4.fn20 S
              (fun q g => NSEq.maxZeroAdd (NSEq.divDefValuationLe (w q) q) (g (σ (A a) x₀)))
            (fun g => NSEq.maxZeroAdd (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((AbcStatement2.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (AbcStatement2.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, fn97 q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            classicalValuationEq (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := x7 x6 L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [classicalValuation_eq_valuation_eq]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, fn97 q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                classicalValuationEq (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [fn97, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                classicalValuationEq (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                classicalValuationEq (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, fn97 q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have h8 := (Finset.mem_filter.1 hq).2
              simp only [fn97, ite_eq_right h8, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (mul_one_add_mul_add h14 h15 q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : NSEqAbsNorm.NSAddEqAdd4.fn20 S field53 m768693 = 0 := by
      have := NSEqAbsNorm.NSAddEqAdd4.sumPrimes_mul_card_algEquiv w τ id M S fun q hq g => by
        rw [id, ← NSEqAbsNorm.NSAbsExistsLies.divDef_comapMap_eq_divDef]
        exact NSEqAbsNorm.NSAbsExistsLies.divDef_eq_zero
            (NSEqAbsNorm.NSAbsExistsLies.liesOver2_comapMap g (hw q)) (hoff q hq).2.2.1
      rw [h11 L w τ M hw h16, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (mul_add_one_mul_pow_add h14 h15) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin

module

public import Arithmetic.CoreLib.OrderDual.ZeroLtSumBoxProd
public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
import Arithmetic.CoreLib.NSComapImpZero.ExistsImpTensorProdAllEq

@[expose] public section

open Finset

namespace CoreLib.OrderDual

open NSAux31 (Cone FinFintypeImpAttributeFin mulFinFintypeEq MonoImpLe Struct14 cone_finFintype_eq_gt)

theorem one_eq_one_and {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.field34 _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.eq25 {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.aux16 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have x2 := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have h8 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have x3 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : MemSetImp}

noncomputable def ν (O : MemSetImp) (B : (∀ v, Y v) → ℚ) (U : FinFintypeImpAttributeFin ℚ V) : ℝ :=
  (sInf {J : ℕ | ZeroLtImpExistsMem O U.f (tensorProd (allEq (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem le189 {U : FinFintypeImpAttributeFin ℚ V} {J : ℕ} (h : ZeroLtImpExistsMem O U.f (tensorProd (allEq (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem eq_and_zeroLt_tensorProd (hB : Integral B) (h0 : B ≠ 0) (U : FinFintypeImpAttributeFin ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ ZeroLtImpExistsMem O U.f (tensorProd (allEq (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | ZeroLtImpExistsMem O U.f (tensorProd (allEq (A := Fin J) univ) B)})
    ⟨_, ZeroLtImpExistsMem.aux280 ((integral_allEq_eq _).tensorProd hB) (NSComapImpZero.ExistsImpTensorProdAllEq.card U.f h0)⟩⟩

theorem monoImp (hB : Integral B) (h0 : B ≠ 0) : MonoImpLe (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := eq_and_zeroLt_tensorProd (O := O) hB h0 U
    exact e ▸ le189 (hU.aux311 ((integral_allEq_eq _).tensorProd hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := eq_and_zeroLt_tensorProd (O := O) hB h0 (mulFinFintypeEq F)
    obtain ⟨J', e', hG⟩ := eq_and_zeroLt_tensorProd (O := O) hB h0 (mulFinFintypeEq G)
    rw [e, e', ← Nat.cast_add]
    exact le189 (zeroLt_add hB h0 hF hG)
  zero A _ := le_antisymm
    ((le189 (J := 0) (ZeroLtImpExistsMem.aux280 ((integral_allEq_eq _).tensorProd hB) (existsImp_zero_imp _).eq52)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem zeroLt_tensorProd {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : ZeroLtImpExistsMem O S T) (h' : ZeroLtImpExistsMem O (tensorProd T U) B) : ZeroLtImpExistsMem O (tensorProd S U) B := by
  obtain ⟨q, hq, hU⟩ := and_integral_smul U
  have back := ExistsImpEq.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.tensorProd _ hU).trans hB (h'.aux311 hB ((ExistsImpEq.aux37 T).tensorProd (ExistsImpEq.smul _ U)))).aux311 hB ((ExistsImpEq.aux37 S).tensorProd back)

def absExistsFinFintype (O : MemSetImp) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × FinFintypeImpAttributeFin ℚ V × ℝ × FinFintypeImpAttributeFin ℚ V) :=
  {r | ∃ S T : FinFintypeImpAttributeFin ℚ V, ZeroLtImpExistsMem O S.f T.f ∧ r = (1, S, 1, T)}

theorem one_mul_one_mul (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ absExistsFinFintype O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := eq_and_zeroLt_tensorProd (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact le189 (zeroLt_tensorProd ((integral_allEq_eq _).tensorProd hB) h hU)

theorem powerOf_add_one_mulFin {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : FinFintypeImpAttributeFin ℚ V) :
    ν O (powerOf (m + 1) T) (mulFinFintypeEq (powerOf (m + 1) S) * (mulFinFintypeEq T * W)) ≤ ν O (powerOf m T) (mulFinFintypeEq (powerOf m S) * (mulFinFintypeEq S * W)) := by
  obtain ⟨J, e, h⟩ := eq_and_zeroLt_tensorProd (O := O) (hT.powerOf m) (powerOf_ne_zero h0 m) (mulFinFintypeEq (powerOf m S) * (mulFinFintypeEq S * W))
  have hint := (integral_allEq_eq (A := Fin J) univ).tensorProd (hT.powerOf (m + 1))
  rw [e]
  refine le189 (((h.tensorProd T hT).zeroLt29 hint ?_).aux311 hint ?_)
  · exact (existsImp_tensorProd4 ..).1.eq52.trans ((ExistsImpEq.aux37 _).tensorProd
      (((ExistsImpEq.aux37 _).tensorProd (existsImp_powerOf_one T).2.eq52).trans (powerOf_add_powerOf T m 1).2.eq52))
  · refine ExistsImpEq.sub' (S := tensorProd (powerOf (m + 1) S) (tensorProd T W.f)) (T := tensorProd (tensorProd (powerOf m S) (tensorProd S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [tensorProd, powerOf, Fin.prod_univ_succ, Fin.tail]
    ring

theorem of_exists_finFintype {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬ZeroLtImpExistsMem O S T) :
    ∃ φ : FinFintypeImpAttributeFin ℚ V → ℝ, Struct14 φ ∧ φ (mulFinFintypeEq T) < φ (mulFinFintypeEq S) ∧ ∀ S' T' : FinFintypeImpAttributeFin ℚ V, ZeroLtImpExistsMem O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, h8⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬ZeroLtImpExistsMem O (powerOf m S) (tensorProd (allEq (A := Fin J) univ) (powerOf m T)) := by
    by_contra! hcon
    exact h (ZeroLtImpExistsMem.zeroLt25 hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => monoImp (O := O) (hT.powerOf m) (powerOf_ne_zero h0 m)
  have hC := (cone_finFintype_eq_gt (K := ℚ) (V := V)).zero3 (absExistsFinFintype O V)
  obtain ⟨f, hf, f1, hR⟩ := one_eq_one_and hC (mulFinFintypeEq S) (mulFinFintypeEq T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (powerOf m T) (mulFinFintypeEq (powerOf m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, one_mul_one_mul (hT.powerOf m) (powerOf_ne_zero h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, tendstoAtTop⟩ := eq_and_zeroLt_tensorProd (O := O) (hT.powerOf (m + 1)) (powerOf_ne_zero h0 _) (mulFinFintypeEq (powerOf (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, cone_finFintype_eq_gt.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => h8 _ J m.succ_pos hc tendstoAtTop)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (powerOf_add_one_mulFin S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := MonoImpLe.fn287 hf.1 f1 (insert (Real.exp η, mulFinFintypeEq T, 1, mulFinFintypeEq S) (absExistsFinFintype O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.one_le15 T t ht
  have h2 : Real.exp η * φ (mulFinFintypeEq T) ≤ 1 * φ (mulFinFintypeEq S) := H _ (.inl rfl)
  nlinarith

theorem aux404 {φ : FinFintypeImpAttributeFin ℚ V → ℝ} (hφ : Struct14 φ) (h6 : ∀ S T : FinFintypeImpAttributeFin ℚ V, ZeroLtImpExistsMem O S.f T.f → φ S ≤ φ T) :
    ∃ F : ImpZeroImp V, F.Struct19 O ∧ ∀ x : Struct33 V, F.val x = Real.log (φ (mulFinFintypeEq (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := ImpZeroImp.eq_log_mulFin_push hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.impFintypeDecidableEqFintypeImp S y fun v => isEmptyElim v, F.impFintypeDecidableEqFintypeImp T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.one_le15 _ t ht)) (h6 _ _ (h.push y))

theorem zeroLt26 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : ImpZeroImp V, F.Struct19 O → F.val (defSumLogStruct S id) ≤ F.val (defSumLogStruct T id)) : ZeroLtImpExistsMem O S T := by
  by_contra hcon
  have x2 := push_ne_zero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, h6⟩ := of_exists_finFintype (O := O) (S := push id S) (hT.push id) x2 fun H =>
    hcon ((H.zeroLt29 hT (NSComapImpZero.existsImp_push2 T)).aux311 hT (NSComapImpZero.existsImp_push S))
  obtain ⟨F, hF, h8⟩ := aux404 hφ h6
  obtain ⟨t, ht⟩ := Function.ne_iff.1 x2
  have hle := h F hF
  rw [h8, h8] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.one_le15 _ t ht)) hlt))

end CoreLib.OrderDual

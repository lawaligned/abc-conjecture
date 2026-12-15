module

public import Arithmetic.CoreLib.FinAddFinFinOption.DefSumLeLogCard
public import Arithmetic.CoreLib.LenNeZero
public import Arithmetic.CoreLib.ZeroLtImpExistsMem.SumBoxProd
public import Arithmetic.CoreLib.NSExistsFinImp.SingleOneSub
import Arithmetic.CoreLib.NSExistsFinImp.DivPowLeExp
import Arithmetic.CoreLib.NSExistsFinImp.Lemmas

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption NSExistsFinImp

private theorem defSum_le_mul_defSum_add_mul_defSum {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : ImpZeroImp Λ} (hF : F.StructMemEqDef) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : ZeroLtImpExistsMem MemSetImp.memEqUniv S (tensorProd (powerOf a T₁) (powerOf β T₂))) :
    F.val (defSumLogStruct S id) ≤ a * F.val (defSumLogStruct T₁ id) + β * F.val (defSumLogStruct T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (ImpZeroImp.Struct19.le' hF ((h₁.1.powerOf _).tensorProd (h₂.1.powerOf _)) (tensorProd_ne_zero (powerOf_ne_zero h₁.2 _) (powerOf_ne_zero h₂.2 _)) h id).trans
    (F.le_add14 ..)

private theorem mul_add_mul_sqrt {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (NS3 → Q) → ℚ} (hL : Struct42 L e b) (h6 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : ZeroLtImpFintypeDecidableEq ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : mulSubOne2 ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.StructMemEqDef)
    (hc₁ : ∀ D : (NS3 → Q) → ℚ, (F.pullback toLpEqGtDivSub).val (defSumLogStruct (eq5 m D) id) ≤ F.val (defSumLogStruct D singleOneSub) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.pullback toLpEqGtDivSub).val (defSumLogStruct (fn41 (absOneNeAnd m) distToLpOne u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (defSumLogStruct (L 0) singleOneSub) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := of_exists_integral (L 0)
  have h₁ : Integral (eq5 m D) ∧ eq5 m D ≠ 0 := ⟨integral7 hint, ne_zero48 hm hD0⟩
  have h₂ := And.intro (integral_len (E := absOneNeAnd m) (len := distToLpOne) (ρ := Real.log (Fintype.card Q)))
    (len_ne_zero (len := distToLpOne) (ρ := Real.log (Fintype.card Q)) (absOne_nonempty hm))
  have hle := zeroLt_memEq_fin_add hL h6 (fun h k hh => defSum_le_mul_mul hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have x2 := defSum_le_mul_defSum_add_mul_defSum (F := F.pullback toLpEqGtDivSub) (ImpZeroImp.Struct19.pullback hF toLpEqGtDivSub) h₁ h₂ hle
  have h8 := mul_log_card_add (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h8
  push_cast at *
  linarith

theorem sub_mul_log_card (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.StructMemEqDef → ∀ (D : (NS3 → Q) → ℚ) (Z : (NS3 → Q) → ℤ),
      (∀ z, |(fn91 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (defSumLogStruct D singleOneSub) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, x2⟩ := ((defSum_eq_gt_eqOne hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := add7 hm
  set β := ⌈mulSubOne2 ε' m q (ρ + 2) + 1⌉₊
  have h6 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((h6.eventually_ge_atTop (Real.log 2 / ε')).and (h6.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, x3, hconst⟩ := hq₀ _ hQ
  have h8 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans h8) (Nat.le_ceil K)
  have key := mul_add_mul_sqrt (struct_eqGt_one_div h8 hE hD') (aux77 (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 x3) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have h9 : F.val (defSumLogStruct (eqGt7 D Z 0) singleOneSub) = F.val (defSumLogStruct D singleOneSub) := F.smul two_ne_zero D singleOneSub
  have h10 : mulSubOne2 ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [mulSubOne2, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ mulSubOne2 ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (zero_le_mulSub hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [h9, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 x2) hu
  rw [h10] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end CoreLib

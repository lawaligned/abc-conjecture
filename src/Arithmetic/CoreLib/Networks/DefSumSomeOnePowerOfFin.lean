module

public import Arithmetic.CoreLib.Networks.ElimAbbrevDefOne
import Arithmetic.CoreLib.Networks.CardMulAbsSmul
import Arithmetic.CoreLib.Networks.Lemmas4
import Arithmetic.CoreLib.Networks.DefSumTensorProdOneOneAllEq
import Arithmetic.CoreLib.Networks.SomeOneNeZeroAnd
import Arithmetic.CoreLib.Networks.ConvexOnUnivEqGt

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEq12
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → Plane} {a p b : Plane}

theorem elimAbbrev_sub_elimAbbrev_mul (hG : Eq10 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (elimAbbrevDefOne p y) - F.g (elimAbbrevDefOne a y)) * Real.log (Fintype.card I) -
        (F.g (elimAbbrevDefOne p y) * Real.log 2 + 2 * F.g (elimAbbrevDefOne p y) * Real.log R) ≤
      F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne b y)) - F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := eq_of_exists_fin G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (defSum_defOne_le_defSum F.toImpZeroImp w T u c y a p).trans (add_le_add_left (le202 T u c F ha) _)
  have stop := (defSum_defOne_le_defSum_oneOne_defOne_add F.toImpZeroImp w T u c y b p hG).trans
    (add_le_add_left ((oneOne_oneOne T u c F.toImpZeroImp y b p).trans (le202 T u c F hp)) _)
  have middle := add_elimAbbrev_mul_log F.toImpZeroImp w u c y p A hinj fun j => someOne_ne_zero_and F.toImpZeroImp u c hG h0 (hA j) hR (elimAbbrevDefOne p y)
  have conv := (convexOn_univ_eq_gt F (fn4 w T u c) (elimAbbrevDefOne p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.zero_le8 (elimAbbrevDefOne a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.zero_le8 (elimAbbrevDefOne p y))
  simp only [defOneOneImp] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem isPretransitive_fin_imp_fin (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem Eq10.powerOf (hG : Eq10 G T u c) (k : ℕ) : Eq10 (Fin k → G) (powerOf k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem defSum_someOne_powerOf_fin (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → Plane) (k : ℕ) :
    F.val (defSumLogStruct (someOneEq (powerOf k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (defSumLogStruct (someOneEq T u c) y') := by
  rw [← F.pow]
  refine F.congr (ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [someOneEq, CoreLib.powerOf, prod_ite_zero, funext_iff]

theorem aux29 (hG : Eq10 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (elimAbbrevDefOne p y) - F.g (elimAbbrevDefOne a y)) * Real.log (Fintype.card I) ≤
      F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne b y)) - F.val (defSumLogStruct (someOneEq T u c) (elimAbbrevDefOne p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine le_zero7 (C := F.g (elimAbbrevDefOne p y) * Real.log 2 + 2 * F.g (elimAbbrevDefOne p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (elimAbbrevDefOne p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := isPretransitive_fin_imp_fin (G := G) (I := I) k
  have h := elimAbbrev_sub_elimAbbrev_mul F (hG.powerOf k) (powerOf_ne_zero h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [defSum_someOne_powerOf_fin, defSum_someOne_powerOf_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end CoreLib.Networks.NSEq12

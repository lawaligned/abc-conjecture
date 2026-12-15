module

public import Arithmetic.CoreLib.NSAbsSumMem.MemEqNormNumTheorem
import Arithmetic.CoreLib.NSAbsSumMem.MulMinAbsNot
import Arithmetic.CoreLib.NSAbsSumMem.SumMulFalseTrue
import Arithmetic.CoreLib.NSAbsSumMem.ZeroLtFinPowFalseEq

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace NSAbsSumMem
open Counting

theorem zMod_span_zMod_range_of_exists_fin (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → zModDefExistsFin, Submodule.span zModDefExistsFin (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → zModDefExistsFin) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → zModDefExistsFin) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  NSDef4.zMod_span_zMod_range_of_exists_fin a

theorem existsImp_eq_gt_add_sum_mem {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {NS3 : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (tendstoAtTop : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, NS3 v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, ExistsImpFin en (fun _ => l) (t j)) :
    ExistsImpFin en (fun _ => l + w) (∑ j ∈ s, t j) :=
  NSDef4.existsImp_eq_gt_add_sum_mem hc tendstoAtTop t s ht

private theorem exp_sub_mul_le {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open NSDef4 in
private theorem existsFin_eq_imp_fin
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (tendstoAtTop : J ≤ 2 ^ n)
    (h : ExistsFinImpSignTypeFin (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (powerOf n (fn164 π (Fin (2 ^ β))))
      (powerOf n (falseEqTrue en (Fin (2 ^ l))))) :
    ExistsFinImpFinImp (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (ExistsImpFin en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => existsImp_fin_imp_and (A j) fun _ => r
  have h6 : ∀ j, ExistsImpFin en (fun _ => l * n) (t j) := fun j =>
    existsImp_eq_gt_iff.2 ((ht j).existsImp2 (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have h8 : ExistsImpFin (NS3 := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    existsImp_eq_gt_iff.2 existsImp_eq_zero
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine ExistsFinImpFinImp.aux143 (J := 2 ^ n) (fun t s ht => existsImp_eq_gt_add_sum_mem en hc le_rfl t s ht) ?_
  refine existsFin_and (b := l * n * Fintype.card P + n) h8 (by positivity) t h6 e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) tendstoAtTop fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (existsImp_eq_gt_iff.1 (h6 j)).aux69 x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast tendstoAtTop
  · have := h fun v => r (x v)
    simp only [hA, r, powerOf_eq_gt_one] at this
    simpa [fn164, apply_ite] using this

open NSDef4 in
private theorem existsFin_eq_imp_fin_of_exists_one
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : ZeroLtImpExistsMem memEqNorm_numTheorem (fn164 π (Fin (2 ^ β))) (falseEqTrue en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      ExistsFinImpFinImp (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (ExistsImpFin en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have h6 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have h8 : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, tendstoAtTop, A, e, Z, hA⟩ := h _ hs n h8 (1 / 2 ^ (C' * n))
  refine existsFin_eq_imp_fin hc π hC' h6 (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at tendstoAtTop
    exact_mod_cast tendstoAtTop
  · refine le_trans (le_of_eq ?_) (exp_sub_mul_le (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem existsGe (h : ¬ ExistsImpZeroFin memEqNorm_numTheorem) : ExistsGeExists := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, x2, x3⟩ := zMod_span_zMod_range_of_exists_fin a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → zModDefExistsFin) × Fin (4 ^ a) → Bool → Fin (a * a) → zModDefExistsFin := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → zModDefExistsFin) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => NSDef4.aux127 hD x3 S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => existsFin_eq_imp_fin_of_exists_one hc π (NSDef4.zeroLt_fin_pow_falseEq h en x3 π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, x2, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end NSAbsSumMem

end CoreLib

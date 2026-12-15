module

public import Arithmetic.CoreLib.Networks.CatEqGtOne
import Arithmetic.CoreLib.Networks.SSupLe

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSAbsInlFalse
open NSFinsetInlFalse
variable {V : Type} [Fintype V] [DecidableEq V] (φ : ImpFintypeImp V)

section Sec45
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem sSup_le_sSup5 {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ) (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.sSupAbsExistsImpZero S wt ≤ φ.sSupAbsExistsImpZero T wt := by
  classical
  refine φ.sSup_le_sSup2 (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (leSum_iff_exists_polynomial.2 fun x => ?_) h0 fun x z _ h => ?_
  · have h6 : sumProdMap (fun v a b => if a = b then Polynomial.X ^ d v a else 0) T x =
        Polynomial.X ^ (∑ v, d v (x v)) * Polynomial.C (T x) := by
      rw [sumProdMap, sum_eq_single x (fun z _ hz => ?_) (by simp)]
      · simp [prod_pow_eq_pow_sum]
      · obtain ⟨v, fn94⟩ := Function.ne_iff.1 hz
        rw [prod_eq_zero (mem_univ v) (by simp [fn94.symm]), zero_mul]
    rw [h6, hS]
    rcases eq_or_ne (T x) 0 with hx | hx
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
    refine ⟨Polynomial.X ^ k * Polynomial.C (T x), by rw [hk, pow_add, mul_assoc], ?_⟩
    rcases k with _ | k <;> simp [hk]
  · rw [show x = z from funext fun v => (ite_ne_right_iff.1 (h v)).1]

theorem sSup_le2 {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ) (h0 : S ≠ 0)
    (h : ∀ n τ, eq7 c S n τ ≠ 0 → eq7 c' T n τ ≠ 0 ∧
      φ.val (eq7 c S n τ) + sumMulNamespace β τ ≤ φ.val (eq7 c' T n τ) + sumMulNamespace β' τ) :
    (φ.sSupAbsExistsImpZero S fun v a => β v (c v a)) ≤ φ.sSupAbsExistsImpZero T fun v a => β' v (c' v a) := by
  refine le45 (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, htop⟩ := φ.zero_and_eq c β h0 m
  rw [mul_one, mul_assoc]
  linarith [(h m τ hτ).2, φ.add_sumMul_le_mul c' β' T m τ (h m τ hτ).1]

theorem pow_smul_eq_sub {a : ℚ} (ha : a ≠ 0) (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih, Nat.cast_succ, sub_sub]

end Sec45

section Sec65
variable {N N' : Struct28 V} (o : V)

theorem eq_gt_add_eq_add (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c :=
  le_antisymm (Struct28.le_add11 φ o h0 fun _ => le_rfl)
    (le_sub_iff_add_le.1 ((Struct28.le_add11 φ o h0 (c := -c) fun _ => by simp).trans_eq (sub_eq_add_neg _ _).symm))

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem injective_eq_gt_one (N : Struct28 V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) := fun p q h =>
  Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def eqOneEq (N : Struct28 V) : Struct28 V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := injective_eq_gt_one ho m₀ N

theorem eqOne_eq_gt_one (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) : (eqOneEq ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  refine Eq.trans ?_ ((Struct28.cat_eq_gt_one (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) h0 w).trans
    (eq_gt_add_eq_add φ o h0 w _))
  exact Struct28.eq105 (N := N.cat (fun _ => true) ho m₀) (N' := eqOneEq ho m₀ N) φ o (fun p => ⟨p, .inl rfl⟩)
    (fun p => ⟨p.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl) (h0.elim fun u hu => ⟨(u, m₀), hu⟩) fun _ => rfl

end unit

open Classical in
theorem le163 (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ} {w : N.X → ℝ}
    (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) : N'.val φ o w' ≤ N.val φ o w := by
  refine φ.sSup_le_sSup4 A (fun x => ?_) (Struct28.ne_zero47 h0) fun x z hz hx => ?_
  · have h1 : fn15 (fun v a b => (A v a b : ℚ)) N.fn161 x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [fn15, Struct28.fn161, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    simp only [h1, ← Int.cast_prod, hA, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    split_ifs <;> simp [hc]
  · obtain ⟨u, rfl⟩ := Struct28.eq203 hz
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero (hA u x ▸ prod_ne_zero_iff.2 fun v _ => hx v)
    obtain ⟨rfl, hk⟩ := ite_ne_right_iff.1 hu'
    simpa using hw u' u hk

end Sec65
end CoreLib.Networks.NSAbsInlFalse

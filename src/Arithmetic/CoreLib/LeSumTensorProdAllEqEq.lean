module

public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
import Arithmetic.CoreLib.NSAux.PowerOfEqSumFin
import Arithmetic.CoreLib.NSAux.SumFinMulCard

@[expose] public section

open Finset Filter Topology

namespace CoreLib

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem LeSumProd.powerOf_eq_sum_powerOf (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, LeSumProd A e S T → powerOf n S = ∑ j, fn15 (B j) (powerOf n T) := by
  refine ⟨NSAux17.wdeg A, fun n => ⟨fun j v a b => (if v = o then (NSAux17.basisUnivTheorem j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (NSAux17.fn144 j), fun j v fn94 a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right fn94, ha, Polynomial.eval_C, one_mul]
  · simp only [NSAux17.powerOf_eq_sum_fin h n x, Finset.sum_apply, NSAux17.eq_gt_eq_one]

theorem ImpZeroImp.eq54 {P : Type} (F : ImpZeroImp P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : LeSumProd A e S T) (y : V → P) : F.val (defSumLogStruct S y) ≤ F.val (defSumLogStruct T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.impFintypeDecidableEqFintypeImp S y fun u => hV.elim u, F.impFintypeDecidableEqFintypeImp T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.zero_le29 _
  obtain ⟨D, hD⟩ := LeSumProd.powerOf_eq_sum_powerOf A e o
  refine NSAux17.le67 D (F.zero_le8 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.sum_le7 (fun j => fn15 (B j) (powerOf n T)) y (s := F.val (defSumLogStruct (powerOf n T) y))
    (fun j _ => F.eq52 ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ powerOf_ne_zero hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def eq60 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem leSum_tensorProd_allEq_eq [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        LeSumProd A e (eq60 S q c T) (tensorProd T (allEq (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨NSAux17.memOneEq (insert q S) (NSAux17.eq10 _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v fn94 a b => ite_eq_right fn94, fun T hT x i hi => ?_⟩
  rw [NSAux17.sum_prod_memOne_mul (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [eq60, h0]
  · rw [NSAux17.sum_fin_mul_card hq hs c x (hT _ h0) rfl hi]
    simp only [eq60, ite_mul, one_mul, zero_mul]

private def memOneEqGtOne {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem defSum_memOne_add_eq {P : Type} (F : ImpZeroImp P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : memOneEqGtOne S q c T ≠ 0) :
    F.val (defSumLogStruct (memOneEqGtOne S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (defSumLogStruct T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := leSum_tensorProd_allEq_eq (Fintype.card M) S hS q hq fun v a => e (c v a)
  have h6 := F.eq54 (hA T fun x hx u hu v fn94 => congrArg e (hc x hx u hu v fn94)) y
  have hres : ExistsImpEq (tensorProd (memOneEqGtOne S q c T) (allEq (A := M) S)) (eq60 S q (fun v a => e (c v a)) T) := by
    refine ExistsImpEq.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v fn94 => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem fn94 hq)]
    simp only [tensorProd, memOneEqGtOne, allEq, eq60, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.eq52 hres y
  have h2 := F.le_add14 T (allEq (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (allEq_eq_ne_zero S), F.defSum_allEq_eq_gt] at h1
  rw [F.defSum_allEq_eq_gt, Fintype.card_fin] at h2
  exact h1.trans (h6.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem powerOf_memOne_eq_memOne_eq_gt_powerOf {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : powerOf n (memOneEqGtOne S q c T) z =
      memOneEqGtOne S q (fun v a i => c v (a i)) (powerOf n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [memOneEqGtOne, powerOf, Fintype.prod_ite_zero, funext_iff, h]

private theorem log_mul_pow_add {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem defSum_memOne_add_eq_gt_mul_log {P : Type} (F : ImpZeroImp P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : memOneEqGtOne S q c T ≠ 0) :
    F.val (defSumLogStruct (memOneEqGtOne S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (defSumLogStruct T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine NSAux17.le48 (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : ExistsImpEq (powerOf n (memOneEqGtOne S q c T)) (memOneEqGtOne S q (fun v a i => c v (a i)) (powerOf n T)) :=
    ExistsImpEq.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (powerOf_memOne_eq_memOne_eq_gt_powerOf S q c T n)
  have h6 : ∀ x, powerOf n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v fn94 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v fn94
  have h1 := defSum_memOne_add_eq F (powerOf n T) y hS h6 hq (hres.ne_zero14 (powerOf_ne_zero h0 n))
  have h2 := F.eq52 hres y
  have h3 := mul_le_mul_of_nonneg_left (log_mul_pow_add (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.zero_le8 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem ImpZeroImp.defSum_eq_gt_mem {P : Type} (F : ImpZeroImp P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (defSumLogStruct (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (defSumLogStruct T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (defSumLogStruct (memOneEqGtOne S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.le84 fun _ ⟨v, fn94⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, fn94⟩
  have x2 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : memOneEqGtOne S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.zero_le29 _) x2
  by_cases hq : q ∈ S
  · refine (F.eq52 (ExistsImpEq.aux36 (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right x2)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [memOneEqGtOne, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := defSum_memOne_add_eq_gt_mul_log F T y hS hc hq h0
    linarith

end CoreLib

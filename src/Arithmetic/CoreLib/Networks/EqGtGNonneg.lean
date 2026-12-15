module

public import Arithmetic.CoreLib.Networks.SSupAbsExistsImpZero
import Arithmetic.CoreLib.Networks.SSupLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section eqGtG_nonneg
variable (F : ImpZeroImp P) (y : V → P)

theorem defSum_tensorProd_allEq_eq_defSum_add_eq {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (defSumLogStruct (tensorProd T (allEq (A := M) S)) y) =
      F.val (defSumLogStruct T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (allEq_eq_ne_zero S), F.defSum_allEq_eq_gt]

def eqGtG_nonneg : ImpFintypeImp V where
  val T := F.val (defSumLogStruct T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.zero_le8 _
  le8 _ := F.le84 (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.eq52 h0
  impFintypeImp hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.sum_le7 T y h h0
  eq54 h _ := F.eq54 h y
  unit := defSum_tensorProd_allEq_eq_defSum_add_eq F y

@[simp] theorem eqGt_eq_defSum (T : (∀ v, X v) → ℚ) : (eqGtG_nonneg F y).val T = F.val (defSumLogStruct T y) := rfl
@[simp] theorem eqGt_eq5 : (eqGtG_nonneg F y).G = F.g y := rfl
@[simp] theorem eqGt_eq_gt (S : Finset V) : (eqGtG_nonneg F y).g S = F.g fun v : S => y v := rfl
end eqGtG_nonneg

namespace ImpFintypeImp
variable (φ : ImpFintypeImp V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem add_sumMul_le_mul (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : eq7 c T n τ ≠ 0) :
    φ.val (eq7 c T n τ) + sumMulNamespace β τ ≤ n * φ.sSupAbsExistsImpZero T fun v a => β v (c v a) :=
  φ.add_le_mul_sSup2 ((Pred19.aux37 _ _).eq7 c β) h

theorem sSup_zero_eq {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.sSupAbsExistsImpZero T 0 = φ.val T := by
  refine le_antisymm (φ.sSup_le3 h0 fun n τ h => by simpa [sumMulNamespace] using φ.le_mul12 h) ?_
  simpa using φ.add_le_mul_sSup3 (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [powerOf]) (by simp) (by simp) h0

theorem sSup_le_sSup_add {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt arg75 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, arg75 v (x v) + c) : φ.sSupAbsExistsImpZero T wt ≤ φ.sSupAbsExistsImpZero T arg75 + c := by
  refine φ.sSup_le3 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : sumMulNamespace wt τ ≤ sumMulNamespace arg75 τ + n * c := by
    rw [sumMul_eq_sum wt (abs_eq2 hz), sumMul_eq_sum arg75 (abs_eq2 hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => arg75 v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (powerOf_ne_zero3 hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.add_sumMul_le_mul (fun _ a => a) arg75 T n τ hp]

private theorem sSup_le_sSup8 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : Pred19 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.sSupAbsExistsImpZero S ws ≤ φ.sSupAbsExistsImpZero T wt := by
  refine φ.sSup_le3 h0 fun n τ hp => φ.add_le_mul_sSup2 (Pred19.eq7 (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.powerOf n

theorem sSup_le_sSup4 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = fn15 (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sSupAbsExistsImpZero S ws ≤ φ.sSupAbsExistsImpZero T wt :=
  φ.sSup_le_sSup8 (.aux201 A h hw) h0

theorem sSup_le_sSup2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : LeSumEqGt A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sSupAbsExistsImpZero S ws ≤ φ.sSupAbsExistsImpZero T wt :=
  φ.sSup_le_sSup8 ⟨A, e, h, hw⟩ h0

theorem sSup_le_sSup7 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sSupAbsExistsImpZero S ws ≤ φ.sSupAbsExistsImpZero T wt :=
  φ.sSup_le_sSup8 ((Pred19.aux37 _ _).pullback f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem sSup_tensorProd_eq_gt {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.sSupAbsExistsImpZero (tensorProd S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.sSupAbsExistsImpZero S ws + φ.sSupAbsExistsImpZero T wt := by
  refine φ.sSup_le3 (tensorProd_ne_zero hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := abs_eq2 hz
  set τ : ∀ v, X v → ℕ := fun v => abs3 Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => abs3 Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, abs3 (fun a => a) (x v) = σ v) :
      eq7 (fun _ a => a) (tensorProd S T) n σ x =
        eq7 (fun _ a => a) S n τ (fun v i => (x v i).1) * eq7 (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [eq_powerOf _ _ hx, eq_powerOf, eq_powerOf]
    · exact prod_mul_distrib
    · exact fun v => abs_eq_abs2 Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => abs_eq_abs2 Prod.fst ((hx v).trans (hσ v).symm)
  have h6 := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : eq7 (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, h6.1⟩
  have h2 : eq7 (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, h6.2⟩
  have hres : ExistsImpEqGtDef (eq7 (fun _ a => a) (tensorProd S T) n σ)
      (tensorProd (eq7 (fun _ a => a) S n τ) (eq7 (fun _ a => a) T n τ')) :=
    existsImp8 (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => abs3 (fun a => a) a = σ v) hsplit
      fun _ => eq_zero53 _ _
  have fn94 := (φ.mono hres hp).trans (φ.impFintypeImp h1 h2)
  have hw : sumMulNamespace (fun v a => ws v a.1 + wt v a.2) σ = sumMulNamespace ws τ + sumMulNamespace wt τ' := by
    rw [sumMul_eq_sum _ hσ, sumMul_eq_sum ws (abs_eq2 h6.1), sumMul_eq_sum wt (abs_eq2 h6.2)]
    simp only [sum_add_distrib]
  linarith [φ.add_sumMul_le_mul (fun _ a => a) ws S n τ h1, φ.add_sumMul_le_mul (fun _ a => a) wt T n τ' h2]

theorem sSup_powerOf_eq_gt {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.sSupAbsExistsImpZero (powerOf n T) (fun v a => ∑ i, wt v (a i)) = n * φ.sSupAbsExistsImpZero T wt := by
  refine le_antisymm (φ.sSup_le3 (powerOf_ne_zero h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.add_le_mul_sSup2 (Pred19.eq7 (fun _ a => a) _ ?_) hp
    exact (Pred19.aux37 _ _).pullback (fun v => curryTransArrowCongr (X v) m n) (fun _ _ => True) (fun z _ => (powerOf_mul_eq_gt T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_curryTrans_eq_sum (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.sSup_zero_eq (powerOf_ne_zero h0 0)
      rw [φ.powerOf_zero_eq_zero] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.sSup_le3 h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.add_le_mul_sSup3 (fun _ a j i => a i j) (fun v a => ∀ i, abs3 (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (powerOf_ne_zero hp n)
    · exact (prod_congr rfl fun i _ => eq_powerOf _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (eq_zero53 _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * sumMulNamespace wt τ = ∑ _i : Fin n, sumMulNamespace wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => sumMul_eq_sum wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem sSup_le_sSup3 (ψ : ImpFintypeImp V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, eq7 (fun _ a => a) T n τ ≠ 0 →
      φ.val (eq7 (fun _ a => a) T n τ) ≤ ψ.val (eq7 (fun _ a => a) T n τ)) :
    φ.sSupAbsExistsImpZero T wt ≤ ψ.sSupAbsExistsImpZero T wt :=
  φ.sSup_le3 h0 fun n τ hp => by linarith [h n τ hp, ψ.add_sumMul_le_mul (fun _ a => a) wt T n τ hp]

private theorem sSup_aux_eq_gt {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.sSupAbsExistsImpZero (aux3 fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.sSupAbsExistsImpZero (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (aux3 fun i => T (u i)) ≠ 0 := aux_ne_zero hu
    have h1 : (aux3 fun i => T (u i)) = powerOf 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [aux3, powerOf]
    have h2 := φ.sSup_zero_eq h0
    rw [h1, φ.powerOf_zero_eq_zero] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.sSup_tensorProd_eq_gt (hu 0) (aux_ne_zero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.sSup_le_sSup7 (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (aux_ne_zero hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem ne_zero_and_add {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      eq7 (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + sumMulNamespace wt τ ≤ ∑ i, φ.sSupAbsExistsImpZero (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, abs3 (fun a => a) (z v) = τ v then aux3 (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [eq_powerOf _ _ hz, powerOf, aux3, Finset.sum_apply, Fintype.prod_sum]
    · simp [eq_zero53 _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [aux3, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.sSup_aux_eq_gt T wt u hT)⟩
    rw [← one_mul (φ.sSupAbsExistsImpZero _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.add_le_mul_sSup3 (fun _ a _ => a) (fun v a => abs3 (fun a => a) a = τ v)
      (fun x hx => by simp [powerOf, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [sumMul_eq_sum wt hx]) hu

theorem sSup_sum_le_add {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.sSupAbsExistsImpZero (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.sSupAbsExistsImpZero (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.sSup_le3 hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.ne_zero_and_add T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - sumMulNamespace wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.sSupAbsExistsImpZero (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem sum_add_le_mul {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem sSup_sum_le_mul {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.sSupAbsExistsImpZero (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.sSupAbsExistsImpZero (T m) wt / G)) := by
  classical
  refine EqGtNe.sSup_le3 (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.ne_zero_and_add T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.sum_add_le_mul W (K := M → Fin (n + 1)) (fun u m => ⟨abs3 (fun a => a) u m, abs_lt_add_one ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.sSupAbsExistsImpZero (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.sSupAbsExistsImpZero (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : abs3 (fun a => a) u = abs3 (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_eq_sum_mul_abs (fun a => a) u fun m => φ.sSupAbsExistsImpZero (T m) wt,
      sum_eq_sum_mul_abs (fun a => a) u' fun m => φ.sSupAbsExistsImpZero (T m) wt, hc]

theorem exp_sSup_sum_div {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.sSupAbsExistsImpZero (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.sSupAbsExistsImpZero (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.sSup_sum_le_mul (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.sSupAbsExistsImpZero (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem zero_and_eq (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, eq7 c T n τ ≠ 0 ∧ n * (φ.sSupAbsExistsImpZero T fun v a => β v (c v a)) ≤ φ.val (eq7 c T n τ) + sumMulNamespace β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), eq7 c T n (fun v l => τ v l) ≠ 0 := fin_add_one_eq_of_sum c T n ▸ powerOf_ne_zero h0 n
  obtain ⟨τ₀, -, x2⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => eq7 c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (eq7 c T n fun v l => τ v l) + sumMulNamespace β fun v l => τ v l) ⟨τ₀, by simpa using x2⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.sSup_powerOf_eq_gt h0, ← log_card_imp_fin, ← fin_add_one_eq_of_sum c T n]
  refine φ.sSup_sum_le_add _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.sSup_zero_eq hσ]
  exact φ.sSup_le_sSup_add hσ fun z hz => by simp [sumMul_eq_sum β (abs_eq2 hz)]

end ImpFintypeImp
end CoreLib.Networks

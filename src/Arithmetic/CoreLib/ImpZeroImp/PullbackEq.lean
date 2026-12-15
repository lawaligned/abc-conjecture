module

public import Arithmetic.CoreLib.ExistsImpAndExistsImpTheoremImp
public import Support.NSAux.Struct.MulFinGenPtBoolEq
import Arithmetic.CoreLib.Def.EqLogZero

@[expose] public section

open Finset Filter Topology

namespace CoreLib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace ImpZeroImp
variable {P Q : Type} (F : ImpZeroImp P)

@[ext] theorem ext {F G : ImpZeroImp P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem eq538 (y : V → P) : F.val (defSumLogStruct (Def.one_one V) y) = 0 := by
  have h0 := Def.one_ne_zero' (V := V)
  have h1 : ExistsImpEq (tensorProd (Def.one_one V) (Def.one_one V)) (Def.one_one V) :=
    ExistsImpEq.sub' (fun _ _ => ()) fun _ => by simp [tensorProd, Def.one_one]
  have h2 : ExistsImpEq (Def.one_one V) (tensorProd (Def.one_one V) (Def.one_one V)) :=
    ExistsImpEq.sub' (fun _ _ => ((), ())) fun _ => by simp [tensorProd, Def.one_one]
  have := le_antisymm (F.mono _ _ y h1 (tensorProd_ne_zero h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith

private theorem defSum_eq_zero [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (defSumLogStruct T y) = 0 :=
  F.impFintypeDecidableEqFintypeImp T y fun u => isEmptyElim u

private theorem zero_le_defSum (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.val (defSumLogStruct T y) := by
  by_cases hT : T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.defSum_eq_zero]
  have h : ExistsImpEq (Def.one_one V) T := by
    convert ExistsImpEq.existsImp_eq_gt_prod (X := fun _ : V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [Def.one_one]
  exact (F.eq538 y).symm.trans_le (F.mono _ _ y h Def.one_ne_zero')

theorem zero_le29 (x : Struct33 P) : 0 ≤ F.val x := F.zero_le_defSum x.T x.y

theorem eq52 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEq S T) (y : V → P) :
    F.val (defSumLogStruct S y) ≤ F.val (defSumLogStruct T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]; exact F.zero_le29 _
  · exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpAndExistsImpTheoremImp S T) (y : V → P) :
    F.val (defSumLogStruct S y) = F.val (defSumLogStruct T y) := le_antisymm (F.eq52 h.1.eq52 y) (F.eq52 h.2.eq52 y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (defSumLogStruct (c • T) y) = F.val (defSumLogStruct T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.defSum_eq_zero, F.defSum_eq_zero]
  refine le_antisymm (F.eq52 (ExistsImpEq.smul c T) y) (F.eq52 ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using ExistsImpEq.smul c⁻¹ (c • T)

theorem le_add14 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (defSumLogStruct (tensorProd S T) y) ≤ F.val (defSumLogStruct S y) + F.val (defSumLogStruct T y) := by
  by_cases h : tensorProd S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.zero_le29 _) (F.zero_le29 _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [tensorProd])

private theorem defSum_eq_zero3 {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (defSumLogStruct S y) = 0 :=
  le_antisymm ((F.eq52 (ExistsImpEq.sub' (T := Def.one_one V) (fun _ _ => ()) h) y).trans (F.eq538 y).le) (F.zero_le29 _)

private theorem defSum_eq_gt_prod {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (defSumLogStruct (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (defSumLogStruct (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.defSum_eq_zero3 (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0 : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.eq52 (ExistsImpEq.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.eq52 (ExistsImpEq.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, tensorProd, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

protected theorem aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (defSumLogStruct (aux3 T) y) = ∑ i, F.val (defSumLogStruct (T i) y) := F.defSum_eq_gt_prod T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (defSumLogStruct (powerOf n T) y) = n * F.val (defSumLogStruct T y) := by
  by_cases hT : T ≠ 0
  · rw [powerOf_eq_aux_eq, F.aux3 _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.defSum_eq_zero3 (fun _ => by simp [powerOf]) y
  · rw [show powerOf (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [powerOf], F.zero]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (defSumLogStruct (CoreLib.push h T) y) = F.val (defSumLogStruct T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT

theorem defSum_le_defSum_comp [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V → V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (defSumLogStruct S y) ≤ F.val (defSumLogStruct T (y ∘ h)) := by
  by_cases hT : T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.zero_le29 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.eq52 (ExistsImpEq.aux36 a (fun v' x v => if fn94 : h v = v' then r v (fn94 ▸ x) else t v) fun z => ?_) y
  simp [hS, CoreLib.push]

theorem defSum_eq_gt_eq [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (defSumLogStruct (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v))) y) =
      F.val (defSumLogStruct S (y ∘ .inl)) + F.val (defSumLogStruct T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.eq52 (T := tensorProd (fun z : ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z : ∀ v, W v => T fun v => r v (z (.inr v))) (ExistsImpEq.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.le_add14 _ _ y).trans (add_le_add
      (F.defSum_le_defSum_comp Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.defSum_le_defSum_comp Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (push_ne_zero hS _) (push_ne_zero hT _)]
    refine F.eq52 (ExistsImpEq.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [tensorProd, CoreLib.push]

private theorem defSum_allEq_eq_mul {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c : ℝ) (y : V → P) :
    F.val (defSumLogStruct (allEq (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.defSum_eq_zero _ y
  · rw [Subsingleton.elim (allEq (A := A) S) 0]; exact F.zero y

private theorem defSum_allEq_eq_bool (y : V → P) :
    F.val (defSumLogStruct (allEq (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem defSum_allEq_eq_fin {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (defSumLogStruct (allEq (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (defSumLogStruct (allEq (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (existsImp_powerOf_allEq_eq univ n) y, F.pow]

protected theorem twistBy {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (defSumLogStruct (allEq (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.defSum_allEq_eq_mul _ _ y
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have hg : 0 ≤ F.g y := div_nonneg (F.zero_le29 _) (Real.log_nonneg one_le_two)
  have hb := F.defSum_allEq_eq_bool y
  have key : ∀ n : ℕ, |n * (F.val (defSumLogStruct (allEq (A := A) (univ : Finset V)) y) - F.g y * Real.log (Fintype.card A))| ≤
      F.g y * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.eq52 (existsImp_allEq_eq_allEq (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).eq52 y
    have h6 := F.eq52 (existsImp_allEq_eq_allEq (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using h2)).eq52 y
    rw [F.defSum_allEq_eq_fin, F.defSum_allEq_eq_fin, hb] at u1 h6
    have l1 : k * Real.log 2 ≤ n * Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have field51 : n * Real.log (Fintype.card A) ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have h8 := mul_le_mul_of_nonneg_left field51 hg
    push_cast at h6 h8
    rw [abs_le]
    constructor <;> linarith
  have := Def.le_zero8 fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem defSum_allEq_eq_gt {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (defSumLogStruct (allEq (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.defSum_allEq_eq_mul _ _ y
  rw [← F.twistBy]
  refine le_antisymm (F.defSum_le_defSum_comp Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [allEq]
  · refine (F.push' Subtype.val (allEq (A := A) (univ : Finset S)) y).symm.trans_le (F.eq52 ?_ y)
    refine ExistsImpEq.sub' (fun v x => if fn94 : v ∈ S then x ⟨v, fn94⟩ else a₀) fun z => ?_
    unfold CoreLib.push allEq
    congr 1
    refine propext ⟨fun H u hu v fn94 => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, fn94] using H ⟨u, hu⟩ (mem_univ _) ⟨v, fn94⟩ (mem_univ _)
    · simpa using H u u.2 v v.2

theorem zero_le8 (y : V → P) : 0 ≤ F.g y := div_nonneg (F.zero_le29 _) (Real.log_nonneg one_le_two)

theorem le84 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.defSum_eq_zero, zero_div]; exact F.zero_le8 _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.eq52 (Def.existsImp_push_allEq_eq f) y'

theorem eq265 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.le84 h.le) (F.le84 h.ge)
theorem allEq_eq {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (defSumLogStruct (allEq (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.defSum_allEq_eq_gt, d, F.eq265 (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]

protected theorem falseEqTrue2 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (defSumLogStruct (falseEqTrue2 en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [Def.falseEq_eq_aux_eq]
  refine (F.aux3 _ (fun e => allEq_eq_ne_zero _) y).trans (sum_congr rfl fun e _ => F.allEq_eq ..)

theorem zero_le22 (p q : P) : 0 ≤ F.d p q := F.zero_le8 _
theorem eq_zero44 (p : P) : F.d p p = 0 := by
  rw [d, g, F.impFintypeDecidableEqFintypeImp _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]

theorem eq137 (p q : P) : F.d p q = F.d q p := F.eq265 (by ext; simp [or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (defSumLogStruct T (Function.update y v q)) ≤ F.val (defSumLogStruct T y) + Real.log A.card * F.d (y v) q := by
  have h := F.eq52 (ExistsImpEqGtDef.existsImp_push_update_tensorProd T some v none A hA).eq52 fun w => w.elim q y
  have hy : (fun w : Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.le_add14 _ _ _).trans_eq ?_)
  rw [F.push', F.allEq_eq, Fintype.card_fin, mul_comm]
  rfl

theorem le_add_sum_log_card (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (defSumLogStruct T y') ≤ F.val (defSumLogStruct T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (defSumLogStruct T (s.piecewise y' y)) ≤
      F.val (defSumLogStruct T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s fn94 ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ fn94] at this
      rw [piecewise_insert, sum_insert fn94]
      linarith
  simpa using key univ

theorem le_add4 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (allEq (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy : Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.defSum_allEq_eq_bool, F.defSum_allEq_eq_bool] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h

theorem le140 (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := F.le84 (by simp [Set.insert_subset_iff])

theorem le_sum2 (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.le_add_sum_log_card (allEq (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.impFintypeDecidableEqFintypeImp _ (fun _ => p) fun _ _ => rfl, F.defSum_allEq_eq_bool, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h

private theorem add_le_add6 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (defSumLogStruct S y) ≤ b)
    (hT : F.val (defSumLogStruct T y) ≤ b) : F.val (defSumLogStruct (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hu : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.zero_le8 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2 : T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.zero_le29 (defSumLogStruct S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.defSum_allEq_eq_bool y).le)

private theorem defSum_sum_mem_le {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (defSumLogStruct (T i) y) ≤ b) :
    F.val (defSumLogStruct (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl : s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, h6, ht⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff h6]
    refine (F.add_le_add6 _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (h6 hi))).trans_eq ?_
    · rw [card_sdiff_of_subset h6]; omega
    · omega
    · push_cast; ring

theorem exp_defSum_add_div (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS : S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (defSumLogStruct (S + T) y) / G) ≤
      Real.exp (F.val (defSumLogStruct S y) / G) + Real.exp (F.val (defSumLogStruct T y) / G) := by
  have ha := F.zero_le29 (defSumLogStruct S y)
  have hb := F.zero_le29 (defSumLogStruct T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.defSum_eq_zero]
  set α := Real.exp (F.val (defSumLogStruct S y) / G) with hα
  set β := Real.exp (F.val (defSumLogStruct T y) / G) with hβ
  have hα1 : 1 ≤ α := Real.one_le_exp (by positivity)
  have h6 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.zero_le8 y
  refine NSAux31.le277 (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := Def.powerOf_add_eq_sum_of_exists S T n
  have h8 : 1 ≤ (α + β) ^ n := one_le_pow₀ (by linarith)
  have h9 : ∀ k ∈ range (n + 1), F.val (defSumLogStruct (W k) y) ≤ G * Real.log ((α + β) ^ n) := fun k hk => by
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.eq52 (hres k) y).trans ((F.le_add14 _ _ y).trans (add_le_add_right (F.le_add14 _ _ y) _))
    rw [F.twistBy, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2 : α ^ k * β ^ (n - k) * n.choose k ≤ (α + β) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α ^ k * β ^ (n - k) * n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.defSum_sum_mem_le W y (mul_nonneg h0.le (Real.log_nonneg h8)) (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) h9
  have h10 : (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n + 1) + 1 = m at h5 h10
  rw [← hW, F.pow] at h5
  have h7 : n * (F.val (defSumLogStruct (S + T) y) / G) ≤ Real.log (2 ^ m) + Real.log ((α + β) ^ n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr

theorem exp_sum_mem_div_le_sum {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V → P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (defSumLogStruct (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (defSumLogStruct (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1 : T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2 : ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.exp_defSum_add_div _ _ y hG h0 h1 h2

private theorem defSum_eq_zero2 (T : (∀ v, X v) → ℚ) {y : V → P} (hg : F.g y = 0) : F.val (defSumLogStruct T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.defSum_eq_zero T y
  have := F.eq52 (ExistsImpEq.twistBy T id fun x _ => ⟨x, rfl⟩) y
  rw [F.twistBy, hg, zero_mul] at this
  exact le_antisymm this (F.zero_le29 _)

theorem sum_le7 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (defSumLogStruct (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (defSumLogStruct (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs : 0 ≤ s := (F.zero_le29 _).trans (h i₀ hi₀)
  have h' : ∀ i, F.val (defSumLogStruct (T i) y) ≤ s := fun i => by
    by_cases hi : T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.zero_le8 y).eq_or_lt with hg | hg
  · rw [F.defSum_eq_zero2 _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.exp_sum_mem_div_le_sum univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s / F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith

theorem le_add9 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (defSumLogStruct (T i) y) ≤ s) :
    F.val (defSumLogStruct (boxProd T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := boxProd_eq_sum_and T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.zero_le8 y) (Real.log_natCast_nonneg _))
  · exact F.sum_le7 S y (fun i _ => (F.eq52 (hres i).eq52 y).trans (h i)) h0

theorem defSum_le_defSum_boxProd {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (defSumLogStruct (T i) y) ≤ F.val (defSumLogStruct (boxProd T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.defSum_eq_zero, F.defSum_eq_zero]
  · exact F.eq52 (ExistsImpEqGtDef.existsImp_boxProd T i).eq52 y

theorem eq_le_add_mul {x : Struct33 P} {N r : ℝ} (hN : x.ExistsFinsetNe N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.le_add_sum_log_card x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr

theorem le_mul13 {x : Struct33 P} {N r : ℝ} (hN : x.ExistsFinsetNe N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.eq_le_add_mul (x := defSumLogStruct x.T fun _ => p) hN x.y hr h
  rwa [F.impFintypeDecidableEqFintypeImp x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def pullback (f : Q → P) : ImpZeroImp Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  impFintypeDecidableEqFintypeImp T y h := F.impFintypeDecidableEqFintypeImp T _ fun u v => congrArg f (h u v)

@[simp] theorem pullback_defSum_eq_defSum (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.pullback f).val (defSumLogStruct T y) = F.val (defSumLogStruct T (f ∘ y)) := rfl
@[simp] theorem pullback_eq_comp (f : Q → P) (y : V → Q) : (F.pullback f).g y = F.g (f ∘ y) := rfl
@[simp] theorem pullback_eq (f : Q → P) (p q : Q) : (F.pullback f).d p q = F.d (f p) (f q) := by
  have : f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, pullback_eq_comp, this]
theorem Struct19.pullback {O : MemSetImp} {F : ImpZeroImp P} (h : F.Struct19 O) (f : Q → P) : (F.pullback f).Struct19 O :=
  fun S T _ => h S T _

def rescaleBy (c : ℝ) (hc : 0 ≤ c) : ImpZeroImp P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  impFintypeDecidableEqFintypeImp T y h := by rw [F.impFintypeDecidableEqFintypeImp T y h, mul_zero]

@[simp] theorem rescaleBy_eq_mul (c : ℝ) (hc : 0 ≤ c) (x : Struct33 P) : (F.rescaleBy c hc).val x = c * F.val x := rfl
@[simp] theorem rescaleBy_eq_mul3 (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.rescaleBy c hc).g y = c * F.g y := mul_div_assoc ..
@[simp] theorem rescaleBy_eq_mul5 (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.rescaleBy c hc).d p q = c * F.d p q := F.rescaleBy_eq_mul3 ..
theorem Struct19.rescaleBy {O : MemSetImp} {F : ImpZeroImp P} (h : F.Struct19 O) (c : ℝ) (hc : 0 ≤ c) : (F.rescaleBy c hc).Struct19 O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc

theorem struct_of_exists_impZero {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → ImpZeroImp P) (f : Struct33 P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : ImpZeroImp P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).Struct19 O) → F.Struct19 O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 x2 H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).impFintypeDecidableEqFintypeImp T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 x2 H)

theorem aux232 {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → ImpZeroImp P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : ImpZeroImp P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).Struct19 O) → F.Struct19 O := by
  choose b hb using h
  have bdd : ∀ x : Struct33 P, ∃ B, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).defSum_eq_zero x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.sumLogCard, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).le_mul13 x.existsFinset_sumLog (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim : ∀ x : Struct33 P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).zero_le29 x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := struct_of_exists_impZero G f hf
  exact ⟨F, hf, hF⟩

theorem tendsto_eq_gt7 {ι : Type*} {l : Filter ι} {G : ι → ImpZeroImp P} {F : ImpZeroImp P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _

open Classical in
noncomputable def eqZeroExp (y : V → P) (G : ℝ) (T : NSAux31.FinFintypeImpAttributeFin ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (defSumLogStruct T.f y) / G)

private theorem eqZero_eq_exp_defSum (y : V → P) (G : ℝ) {T : NSAux31.FinFintypeImpAttributeFin ℚ V} (hT : T.f ≠ 0) :
    F.eqZeroExp y G T = Real.exp (F.val (defSumLogStruct T.f y) / G) := ite_eq_right hT

private theorem eqZero_mulFin_zero_imp (y : V → P) (G : ℝ) {A : Type} [Fintype A] :
    F.eqZeroExp y G (NSAux31.mulFinFintypeEq (0 : (V → A) → ℚ)) = 0 := ite_eq_left rfl

theorem struct_eqZero [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : NSAux31.Struct14 (F.eqZeroExp y G) := by
  have nn : ∀ T, 0 ≤ F.eqZeroExp y G T := fun T => by
    unfold eqZeroExp; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le : ∀ T : NSAux31.FinFintypeImpAttributeFin ℚ V, F.eqZeroExp y G T ≤ Real.exp (F.val (defSumLogStruct T.f y) / G) := fun T => by
    unfold eqZeroExp; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.eqZero_mulFin_zero_imp y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS : S.f = 0
    · rw [eqZeroExp, ite_eq_left hS]; exact nn T
    · rw [F.eqZero_eq_exp_defSum y G hS, F.eqZero_eq_exp_defSum y G (ExistsImpEq.ne_zero14 H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.eq52 H y) h0.le)
  · by_cases hS : S = 0
    · rw [hS, zero_add, F.eqZero_mulFin_zero_imp, zero_add]
    by_cases hT : T = 0
    · rw [hT, add_zero, F.eqZero_mulFin_zero_imp, add_zero]
    rw [F.eqZero_eq_exp_defSum y G (T := NSAux31.mulFinFintypeEq S) hS, F.eqZero_eq_exp_defSum y G (T := NSAux31.mulFinFintypeEq T) hT]
    exact (le _).trans (F.exp_defSum_add_div S T y hG h0 hS hT)
  · rw [F.eqZero_eq_exp_defSum y G (T := 1) Def.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a / G)) (F.eq538 y)).trans (by simp)
  · by_cases h : S.f = 0 ∨ T.f = 0
    · have : (S * T).f = 0 := funext fun z => by
        show S.f _ * T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [eqZeroExp, ite_eq_left this]
      rcases h with h | h <;> simp [eqZeroExp, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.eqZero_eq_exp_defSum y G hS, F.eqZero_eq_exp_defSum y G hT, F.eqZero_eq_exp_defSum y G (T := S * T) (tensorProd_ne_zero hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl

theorem eqZero_eq_div [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    NSAux31.d (F.eqZeroExp y G) u v = F.d (y u) (y v) / G := by
  have h : NSAux31.genPt ℚ Bool u v v = allEq {u, v} := funext fun z => by
    simp [NSAux31.genPt, NSAux31.indic_eq_one_prj, Def.allEq_eq_one_zero]
  rw [NSAux31.d, NSAux31.g, h, F.eqZero_eq_exp_defSum y G (T := NSAux31.mulFinFintypeEq (allEq {u, v})) (allEq_eq_ne_zero _), Real.log_exp,
    F.allEq_eq, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem eq_log_mulFin_push [Fintype P] [DecidableEq P] [Inhabited P] {φ : NSAux31.FinFintypeImpAttributeFin ℚ P → ℝ} (h : NSAux31.Struct14 φ) :
    ∃ F : ImpZeroImp P, ∀ x : Struct33 P, F.val x = Real.log (φ (NSAux31.mulFinFintypeEq (CoreLib.push x.y x.T))) := ⟨Def.eqLogZero h, fun _ => rfl⟩

end ImpZeroImp

end CoreLib

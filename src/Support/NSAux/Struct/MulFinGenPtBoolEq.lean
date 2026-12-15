module
public import Support.NSAux.FinFintypeImpAttributeFin
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace NSAux31
open Finset Filter
set_option linter.unusedSectionVars false

lemma le277 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : FinFintypeImpAttributeFin K V → ℝ}

noncomputable def genPt (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  indic (x u = x v ∧ x u = x w)

noncomputable def g (φ : FinFintypeImpAttributeFin K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (mulFinFintypeEq (genPt K Bool u v w))) / Real.log 2
noncomputable def d (φ : FinFintypeImpAttributeFin K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma Struct14.mulFin_genPt_le_mulFin (h : Struct14 φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (mulFinFintypeEq (genPt K X u v w)) ≤ φ (mulFinFintypeEq (genPt K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.eq52 (ExistsImpEq.sub' (fun _ => e) fun x => by simp [genPt])

lemma Struct14.mulFin_genPt_fin_imp (h : Struct14 φ) (n u v w) :
    φ (mulFinFintypeEq (genPt K (Fin n → X) u v w)) = φ (mulFinFintypeEq (genPt K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [genPt, powerOf, prod_indic_eq_indic, funext_iff, forall_and]

lemma Struct14.one_le_mulFin_genPt (h : Struct14 φ) [Nonempty X] (u v w) : 1 ≤ φ (mulFinFintypeEq (genPt K X u v w)) :=
  h.one_le15 _ (fun _ => Classical.arbitrary X) (by simp [genPt])

lemma Struct14.zero_le8 (h : Struct14 φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_mulFin_genPt u v w)) (Real.log_nonneg one_le_two)
lemma Struct14.zero_le22 (h : Struct14 φ) (u v) : 0 ≤ d φ u v := h.zero_le8 ..

lemma Struct14.mulFin_genPt_bool_eq (h : Struct14 φ) (u v w) : φ (mulFinFintypeEq (genPt K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_mulFin_genPt u v w))]

lemma Struct14.mulFin_genPt_eq_card (h : Struct14 φ) [Nonempty X] (u v w) :
    φ (mulFinFintypeEq (genPt K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.zero_le8 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le277 (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (le277 (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.one_le_mulFin_genPt u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.mulFin_genPt_fin_imp, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.mulFin_genPt_le_mulFin (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.mulFin_genPt_fin_imp, h.mulFin_genPt_bool_eq, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.mulFin_genPt_le_mulFin (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.mulFin_genPt_fin_imp, h.mulFin_genPt_bool_eq, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma Struct14.mulFin_genPt_le_pow (h : Struct14 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (mulFinFintypeEq (genPt K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (genPt K X u v w) 0, h.zero]; positivity
  · rw [h.mulFin_genPt_eq_card, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.zero_le8 ..)

lemma Struct14.pow_mul_le_mulFin (h : Struct14 φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (mulFinFintypeEq (genPt K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.mulFin_genPt_eq_card, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.zero_le8 ..)

lemma aux370 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma ExistsImpEq.move (u v : V) (G : X → (V → Y) → K) : ExistsImpEq (eqGt18 u G) (tensorProd (genPt K X u v v) (eqGt18 v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact ExistsImpEq.sub' (fun _ s => (s.1, s)) fun x => by simp [tensorProd, genPt]
  · refine ExistsImpEq.trans (T := eqGt18 v fun (t : X) (z : V → X × Y) =>
      indic ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact ExistsImpEq.existsImp_eqGt2 v (fun _ _ => (1:K)) fun z => by simp [eqGt18]
    · exact ExistsImpEq.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [tensorProd, genPt, eqGt18, huv]

lemma Struct14.move (h : Struct14 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (mulFinFintypeEq (eqGt18 u G)) ≤ 2 ^ (r * d φ u v) * φ (mulFinFintypeEq (eqGt18 v G)) := by
  refine (h.eq52 (ExistsImpEq.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.mulFin_genPt_le_pow hr ..) (h.zero_le29 _)

lemma eq137 (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [genPt]; congr 1; grind

lemma Struct14.eq_zero44 (h : Struct14 φ) (u) : d φ u u = 0 := by
  refine le_antisymm (aux370 ?_) (h.zero_le22 ..)
  rw [d, ← h.mulFin_genPt_bool_eq, Real.rpow_zero]
  convert h.mulFin_imp_eq_gt u fun _ : Bool => (1:K) using 3; ext; simp [genPt]

lemma Struct14.le_one22 (h : Struct14 φ) (u v) : d φ u v ≤ 1 := by
  refine aux370 ?_
  rw [d, ← h.mulFin_genPt_bool_eq, Real.rpow_one]
  refine (h.sum_le7 (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [genPt]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.mulFin_imp_eq_gt v fun s => if s = b then 1 else 0)
    exact h.eq52 (ExistsImpEq.loc2 u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma Struct14.fn103 (h : Struct14 φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine aux370 ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => indic (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.mulFin_genPt_bool_eq u w, ← h.mulFin_genPt_bool_eq v w]
  refine (h.eq52 (ExistsImpEq.sub' (fun _ s => (s, s)) fun x => by simp [genPt, eqGt18])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases fn94 : v = w
  · subst fn94
    exact (h.mulFin_imp_eq_gt v fun s : Bool × Bool => indic (s.1 = s.2)).trans (h.one_le_mulFin_genPt ..)
  · exact h.eq52 (ExistsImpEq.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [genPt, eqGt18, fn94])

lemma Struct14.fn69 (h : Struct14 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (mulFinFintypeEq fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.eq52 (ExistsImpEq.existsImp_eq_gt_sum_mul_eqGt p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.mulFin_imp_eq_gt q fun s : X × Y => b s.2 s.1)

end NSAux31

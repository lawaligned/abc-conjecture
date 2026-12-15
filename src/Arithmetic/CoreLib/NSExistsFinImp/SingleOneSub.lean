module

public import Arithmetic.CoreLib.FinAddFinFinOption.DefSumLeLogCard
public import Arithmetic.CoreLib.LenNeZero

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

noncomputable def singleOneSub (l : NS3) : Plane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace NSExistsFinImp

variable {m : ℕ}

def eqDefDecidableEq (m : ℕ) (e b : Bool) : Pred59 m := fn110 m (!b) (e != b)

def fn264 (m : ℕ) (A : Type) [DecidableEq A] : (Pred59 m → Bool → A) → ℚ := falseEqTrue2 (eqDefDecidableEq m) fun _ => A

def fn184 (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (Pred59 m → (LabelledNetwork (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorProd (push eqOne2 (fn107 (2 * m) A)) (fn264 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem defSum_eq_trueFalse_mul [Nonempty A] (F : ImpZeroImp (Pred59 m)) :
    F.val (defSumLogStruct (fn264 m A) id) = trueFalseAdd F.d * Real.log (Fintype.card A) := by
  rw [fn264, F.falseEqTrue2]
  simp only [Fintype.sum_bool, eqDefDecidableEq, trueFalseAdd, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem mul19 [Nonempty A] {g : ℕ} (F : ImpZeroImp P) (y : LabelledNetwork g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (defSumLogStruct (fn107 g A) y) := by
  rw [← F.falseEqTrue2 (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : LabelledNetwork g)) (fun _ => A) y]
  refine F.eq52 (ExistsImpEq.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [falseEqTrue2, fn107, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem dist_toLp_eqOne_false (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (toLpEqGtDivSub (eqOne2 (i, false, j))) (toLpEqGtDivSub (eqOne2 (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [toLpEqGtDivSub, eqOne2, Real.dist_eq] <;> field_simp <;> ring

theorem dist_toLp_eq_mul (hm : 0 < m) (a b : Bool) :
    dist (toLpEqGtDivSub (fn110 m a b)) (toLpEqGtDivSub (fn110 m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [toLpEqGtDivSub, fn110, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem mul_log_card_add [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.pullback toLpEqGtDivSub).val (defSumLogStruct (fn184 m A B) id) := by
  have h1 : fn107 (2 * m) A ≠ 0 := fun h => by
    simpa [fn107] using congrFun h fun _ => Classical.arbitrary A
  have h2 : fn264 m B ≠ 0 := fun h => by
    simpa [fn264, falseEqTrue2] using congrFun h fun _ _ => Classical.arbitrary B
  rw [fn184, ImpZeroImp.mul _ _ _ _ (push_ne_zero h1 _) h2, defSum_eq_trueFalse_mul, ImpZeroImp.push']
  refine add_le_add (le_trans (le_of_eq ?_) (mul19 _ _)) (le_of_eq ?_)
  · simp only [ImpZeroImp.pullback_eq, F.eqDist, Function.comp, id, dist_toLp_eqOne_false hm]
    simp
    ring
  · have h3 := dist_toLp_eq_mul hm true true
    have h4 := dist_toLp_eq_mul hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [trueFalseAdd, ImpZeroImp.pullback_eq, F.eqDist, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem of_exists_integral [Nonempty Q] (D : (NS3 → Q) → ℚ) : ∃ D' : (NS3 → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : ImpZeroImp P) (y : NS3 → P), F.val (defSumLogStruct D' y) = F.val (defSumLogStruct D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.zero_le29 _)
    have h := F.eq52 (S := fun _ : NS3 → Q => 1) (T := allEq (A := Unit) univ)
      (ExistsImpEq.sub' (fun _ _ => ()) fun _ => by simp [allEq]) y
    simpa [F.twistBy] using h
  · obtain ⟨q, hq, hint⟩ := and_integral_smul D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def eq5 (m : ℕ) (D : (NS3 → Q) → ℚ) : (Pred59 m → Σ _ : Struct63 (2 * m), NS3 → Q) → ℚ :=
  boxProd (X := fun (_ : Struct63 (2 * m)) (_ : Pred59 m) => NS3 → Q) fun α => push (target α) D

theorem integral7 {D : (NS3 → Q) → ℚ} (h : Integral D) : Integral (eq5 m D) :=
  Integral.boxProd fun _ => h.push _

theorem ne_zero48 (hm : 0 < m) {D : (NS3 → Q) → ℚ} (h : D ≠ 0) : eq5 m D ≠ 0 :=
  (ExistsImpEqGtDef.existsImp_boxProd _ fun _ => ⟨0, by omega⟩).eq52.ne_zero14 (push_ne_zero h _)

theorem defSum_target_le_defSum (F : ImpZeroImp (Pred59 m)) (D : (NS3 → Q) → ℚ) (α : Struct63 (2 * m)) :
    F.val (defSumLogStruct D (target α)) ≤ F.val (defSumLogStruct (eq5 m D) id) := by
  refine le_trans (le_of_eq ?_) (F.defSum_le_defSum_boxProd _ id α)
  rw [F.push']
  rfl

theorem toLp_target_eq (hm : 0 < m) (α : Struct63 (2 * m)) (l : NS3) :
    toLpEqGtDivSub (target α l) = singleOneSub l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [toLpEqGtDivSub, target, singleOneSub] <;> field_simp <;> ring
  · simp [toLpEqGtDivSub, target, singleOneSub, h]
    field_simp
    ring

end

def absOneNeAnd (m : ℕ) : Finset (Pred59 m × Pred59 m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (fn110 m a b, fn110 m (!a) (!b))}

noncomputable def distToLpOne (e : Pred59 m × Pred59 m) : ℝ := dist (toLpEqGtDivSub e.1) (toLpEqGtDivSub e.2)

theorem zero_lt_distTo (hm : 0 < m) : ∀ e ∈ absOneNeAnd m, 0 < distToLpOne e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : Plane => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem absOne_nonempty (hm : 0 < m) : (absOneNeAnd m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [fn110] at this
    omega

theorem neImp_rescaleBy_inv_inv_nonneg (F : ImpZeroImp (Pred59 m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ absOneNeAnd m, F.d e.1 e.2 ≤ s * distToLpOne e) :
    NeImpLe (F.rescaleBy s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [ImpZeroImp.rescaleBy_eq_mul5, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.eq_zero44, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem add7 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (NS3 → Q) → ℚ),
      (F.pullback toLpEqGtDivSub).val (defSumLogStruct (eq5 m D) id) ≤ F.val (defSumLogStruct D singleOneSub) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.pullback toLpEqGtDivSub).val (defSumLogStruct (fn41 (absOneNeAnd m) distToLpOne u) id) ≤ u + c := by
  set G : ℝ := ∑ v : Pred59 m, dist (toLpEqGtDivSub (0 : Pred59 m)) (toLpEqGtDivSub v)
  set L : ℝ := ∑ e : Pred59 m × Pred59 m, distToLpOne e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (Struct63 (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(absOneNeAnd m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (Struct63 (2 * m))) + (L + G * Real.log #(absOneNeAnd m)), fun F => ?_⟩
  have hg : (F.pullback toLpEqGtDivSub).g (id : Pred59 m → Pred59 m) ≤ G := by
    simpa [F.eqDist] using (F.pullback toLpEqGtDivSub).le_sum2 (id : Pred59 m → Pred59 m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.pullback toLpEqGtDivSub).le_add9 _ id (F.zero_le29 (defSumLogStruct D singleOneSub)) fun α => le_of_eq ?_).trans ?_
    · rw [ImpZeroImp.push', ImpZeroImp.pullback_defSum_eq_defSum,
        ← F.eq_gt_add_eq2 (defSumLogStruct D singleOneSub) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => toLp_target_eq hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.pullback toLpEqGtDivSub).defSum_len_le_add hu hL fun e he => ⟨zero_lt_distTo hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := distToLpOne) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [ImpZeroImp.pullback_eq, F.eqDist]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end NSExistsFinImp

end CoreLib

module

public import Arithmetic.CoreLib.Networks.InlFalseInl
public import Arithmetic.CoreLib.Networks.SumMemLogMulDefSumSubSInf
import Arithmetic.CoreLib.Networks.IntegralIoiEqGtEqGt
import Arithmetic.CoreLib.Networks.AbsTheoremZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open NSTypeEqGt
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BitIdx} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem absInl_eq_gt_absInl (s : ImpImp4 BitIdx ρ κ) (j : ℕ) : absInlFalse5 s I E j = fun v a => absInlFalse3 s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem ne_zero33 [Nonempty ρ] {s : ImpImp4 BitIdx ρ κ} {Q : VarPath BitIdx → Prop} (hs : s.AndAnd Q) {j : ℕ} (hj : #I ≤ j) :
    eq21 s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := CMFieldProperties.nonempty6 hj
  refine Function.ne_iff.2 ⟨absInlFalse4 s I E j r i ω, ?_⟩
  simp [absInl_eq2, hi]

theorem integral6 (s : ImpImp4 BitIdx ρ κ) (j : ℕ) : Integral (eq21 s I E j) := integral4

theorem sum_inlFalse_eq_and {s : ImpImp4 BitIdx ρ κ} {j n : ℕ} {τ} (h : eqGtEq7 s I E j n τ ≠ 0) :
    ∑ i, inlFalseInl τ i = n ∧ ∑ r, fn27 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := typeEq h
  exact ⟨ho.along ▸ sum_abs_eq_gt i, ho.row ▸ sum_abs_eq_gt r⟩

private def field9 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem zero_le_field (E : Finset ℝ) : 0 ≤ field9 E := sum_nonneg fun _ _ => abs_nonneg _

private theorem le_field {e : ℝ} (he : e ∈ E) : e ≤ field9 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem le_halfPerimeter_absInl_and (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.halfPerimeter (absInlFalse6 E j L) ∧ Flat.halfPerimeter (absInlFalse6 E j L) ≤ L + K * logRatio j := by
  refine ⟨Real.pi * field9 E, fun j L hL => ?_⟩
  have hd : dist (0 : Plane) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (absInlFalse6 E j L)).isBounded
  have hδ : 0 ≤ field9 E * logRatio j := mul_nonneg (zero_le_field E) (zero_lt_logRatio j).le
  rw [halfPerimeter_eq_mul_range2]
  refine ⟨hd.ge.trans (dist_le_mul3 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := mul_le_mul_add (K := Set.range (absInlFalse6 E j L)) (Set.finite_range ![(0 : Plane), !₂[0, L]]).isBounded hδ ?_
  · rwa [← halfPerimeter_eq_mul_range2 ![(0 : Plane), !₂[0, L]], halfPerimeter_eq_dist, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [absInlFalse6] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [absInlFalse6] using hδ⟩
  · have he : 0 ≤ e * logRatio j := mul_nonneg (hE e e.2).le (zero_lt_logRatio j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_field e.2) (zero_lt_logRatio j).le)⟩
    simp [absInlFalse6, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section le_le
variable {s : ImpImp4 BitIdx ρ κ} {j n : ℕ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}

private theorem neZero_eqGt_eq_gt (hs : s.AndAnd (Local2 I E)) (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    NeZeroLe (eqGtEq7 s I E j n τ) (fun e : E => e * logRatio j) (field9 E * logRatio j)
      (carrierEqAbsEqGt (eqGtEq7 s I E j n τ)) (evalMonoidHomCompCarrierEq _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := nonempty_and_nonempty_and hn h
  exact neZero_eqGt_eq_gt_mul_logRatio_mul (fun c => (hs.1 c).2.1.mono) (zero_le_field E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, le_field he⟩) h

private theorem logAbs_eqGt_inl_false_le_logAbs_eqGt (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) : logAbsExists (eqGtEq7 s I E j n τ) (.inl false) ≤
    logAbsExists (eqGtEq7 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (logAbs_eqGt_inl_false hn h).trans (add_le_add_left (mul_le_logAbs_eqGt h) _)

private def fieldPowMul (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BitIdx) (E : Finset ℝ) : ℝ :=
  field9 E ^ 2 * (2 * (Real.log (Fintype.card (ImpFinSize I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem zero_le_fieldPow : 0 ≤ fieldPowMul ρ κ I E := by
  unfold fieldPowMul
  positivity

private theorem logAbs_eqGt_inl_mul (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) (b : Bool) :
    logAbsExists (eqGtEq7 s I E j n τ) (.inl b) * (field9 E * logRatio j) ^ 2 ≤ fieldPowMul ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : logAbsExists (eqGtEq7 s I E j n τ) (.inl b) ≤
      n * (fn83 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [logAbs_eqGt_inl_false hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [logAbs_eqGt_inl_true2 hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (fn83 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * logRatio j ^ 2 ≤
      2 * (Real.log (Fintype.card (ImpFinSize I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [mul_logRatio_pow_le I j, mul_le_mul_of_nonneg_left (logRatio_pow_le j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (field9 E)))
  rw [fieldPowMul]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (field9 E * logRatio j))]

private theorem integralIoi_eqGt_eq_gt_mul_logRatio_le (hs : s.AndAnd (Local2 I E)) (hn : 0 < n) (h : eqGtEq7 s I E j n τ ≠ 0) :
    integralIoiZero (eqGtEq7 s I E j n τ) (fun e : E => e * logRatio j) ≤
      ∑ c, inlFalseInl τ c * logRatioDivMul (s.x c) I j + field9 E * Real.log (Fintype.card κ) * n :=
  integralIoi_eqGt_eq_gt (fun c => (hs.1 c).2.1) (zero_le_field E) (fun _ => le_field) hn h

private theorem imp_eqGt_absInl_sub (hs : s.AndAnd (Local2 I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → eqGtEq7 s I E j n τ ≠ 0 →
    n * L * (fn83 I j + Real.log (Fintype.card ρ)) + ∑ i, inlFalseInl τ i * logRatioDivMul (s.x i) I j - D ≤ f →
    Imp (eqGtEq7 s I E j n τ) (absInlFalse6 E j L) (f - 1)
      (logAbsExists (eqGtEq7 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have h8 : 0 ≤ field9 E * c := mul_nonneg (zero_le_field E) hc
  have hq := zero_le_fieldPow (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (field9 E * c + c + fieldPowMul ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h6 := (neZero_eqGt_eq_gt hs hn h).fn134 (D := D + field9 E * c * n + 1) hL (by positivity) (by positivity)
    (logAbs_eqGt_inl_false_le_logAbs_eqGt hn h) (logAbs_eqGt_inl_mul hn h)
  rw [← absInl_eq_absInl_eq] at h6
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (logAbs_eqGt_inl_true2 hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (zero_le_halfPerimeter k)) _)
    (h6 G (by linarith [integralIoi_eqGt_eq_gt_mul_logRatio_le hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg h8 hc) hq)]

end le_le

theorem defSum_eqGt_absInl_le {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → eqGtEq7 s I E j n τ ≠ 0 →
    G.val (defSumLogStruct (eqGtEq7 s I E j n τ) (absInlFalse6 E j L)) ≤
      n * L * (fn83 I j + ∑ r, Real.negMulLog (fn27 τ r / n)) +
        ∑ i, inlFalseInl τ i * logRatioDivMul (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + field9 E * Real.log (Fintype.card κ) + fieldPowMul ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [absInl_eq_absInl_eq]
  linarith [(neZero_eqGt_eq_gt hs hn h).le108 G hL, logAbs_eqGt_inl_false_le_logAbs_eqGt hn h, integralIoi_eqGt_eq_gt_mul_logRatio_le hs hn h,
    logAbs_eqGt_inl_mul hn h false, mul_le_mul_of_nonneg_left (logAbs_eqGt_inl_true_le_mul_add hn h) (zero_le_one.trans hL)]

open Classical in
private theorem sum_mem_log_mul2 (C : SetFlatClosed) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → Plane} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.halfPerimeter y) (h6 : Imp T y (C.F.val (defSumLogStruct T y) - 1) (logAbsExists T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (defSumLogStruct T y) - sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ (Flat.halfPerimeter y) T y) ≤ h + j :=
  sum_mem_log_mul_defSum_sub_sInf C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy h6 (fun a => hh a _ (by simp)) S hS

theorem sum_mem_log_mul_of_exists_le (C : SetFlatClosed) {s : ImpImp4 BitIdx ρ κ} (hs : s.AndAnd (Local2 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → eqGtEq7 s I E j n τ ≠ 0 →
      n * L * (fn83 I j + Real.log (Fintype.card ρ)) + ∑ i, inlFalseInl τ i * logRatioDivMul (s.x i) I j - D ≤
        C.F.val (defSumLogStruct (eqGtEq7 s I E j n τ) (absInlFalse6 E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = fn27 τ r) ∧
        (∀ i, ∑ r, π r i = inlFalseInl τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (defSumLogStruct (eqGtEq7 s I E j n τ) (absInlFalse6 E j L)) -
          sInfAbsExistsFinImpEq C.F.toImpZeroImp ℓ (Flat.halfPerimeter (absInlFalse6 E j L)) (eqGtEq7 s I E j n τ) (absInlFalse6 E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (fn27 τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, h6⟩ := imp_eqGt_absInl_sub hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, x2⟩ := sum_mem_abs_eqGt_of_exists_fin hn h
  have hν (a : ρ) : ∑ c, fn202 r i a c = fn27 τ a := (sum_eq_abs_eq r i a).trans (congrFun ho.row a)
  refine ⟨fn202 r i, fun a c h0 => ne_of_eq_zero.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_eq_abs_eq_gt r i c).trans (congrFun ho.along c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := nonempty_and_nonempty_and hn h
  obtain ⟨_, hV⟩ := le_halfPerimeter_absInl_and (hs.1 c).2.2.1
  have h8 : 0 < L := by linarith
  have hA := sum_mem_log_mul2 C integral_eqGt h (by positivity) (h8.trans_le (hV j L h8.le).1)
    (h6 j n L D _ τ hL hn hD h hf) x2 S hS
  have h9 : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have h10 : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [mulSumDiv, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end CoreLib.Networks

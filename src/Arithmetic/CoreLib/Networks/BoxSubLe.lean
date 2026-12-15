module

public import Arithmetic.CoreLib.Networks.DefSumAbsInlLeMul
public import Arithmetic.CoreLib.Networks.EqGtEqGtOneAddHalfPerimeterSub

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → Plane} {q : A} {ϖ L : ℝ}

structure BoxSubLe (k : A → Plane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem BoxSubLe.zero_le29 (h : BoxSubLe k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → Plane) (ϖ : ℝ) : A ⊕ Fin 2 → Plane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem halfPerimeter_sub_halfPerimeter_eq (h : BoxSubLe k q ϖ) : halfPerimeter (hat k ϖ) - halfPerimeter k = ϖ / 2 - integralMulRange k := by
  have h1 := halfPerimeter_elim_sub_eq k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : Plane) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← integralZero_add_integralMul_eq]
  ring

private def fam (ξ : E → ℝ) (L : ℝ) (k : A → Plane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : Plane :=
  absInlFalse ξ L p.1 + hat k ϖ p.2

private def eq21 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem one_eq8 (v : Bool ⊕ E) : (eq21 q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem fam_eq_absInl_add (h : BoxSubLe k q ϖ) (v : Bool ⊕ E) :
    fam ξ L k ϖ (eq21 q v) = absInlFalse ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [fam, eq21, hat, absInlFalse, h.right]
  · exact add_zero _

private theorem fam_inl_false_inr : fam ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem eqGt_fam_inl_true (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) (hk : BoxSubLe k q ϖ) :
    eqGtDefImpSetoid G (fn22 T) (fam ξ L k ϖ) (eq9 (fn203 T) {.inl true}ᶜ (fn203 T (.inl false))) ≤
      G.val (defSumLogStruct (sumEqOne T A) fun p => absInlFalse ξ L p.1 + k p.2) + (ϖ / 2 - integralMulRange k) * logAbsExists T (.inl false) := by
  let := smulEqGt h
  have := nonempty_neZero h.ne
  have : Nonempty A := ⟨q⟩
  have chain := eqGt_eq_gt_one_add_le_eqGt (Γ := Γ) G (fn22 T) (absInlFalse ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (letI9 h)
    (fun v _ => letI6 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : eqGtDefImpSetoid G (fn22 T) (fam ξ L k ϖ) (eq9 (fn203 T) {.inl true}ᶜ ⊤) ≤
        eqGtDefImpSetoid G (fn22 T) (fun p : (Bool ⊕ E) × A => absInlFalse ξ L p.1 + k p.2) fun p => fn203 T p.1 := by
      refine eqGt_le_eqGt G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [eq9])]
    rw [defSum_sumEq_eq_eqGt, ← halfPerimeter_sub_halfPerimeter_eq hk, logAbs_eq]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) fn94 ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 fn94)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, inl_false_le_inr h e', absurd ((h.range e).1.trans hle) (by norm_num), inr_le_inr h hle]

private theorem div_le_fam_inl (hξ : ∀ e, 0 ≤ ξ e) (hk : BoxSubLe k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ fn269 (fam ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (eq21 q)) -
      fn269 (fam ξ L k ϖ) (univ.image (eq21 q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := halfPerimeter_option_eq_gt_elim_sub (absInlFalse ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [absInlFalse, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.zero_le29])
  have h1 : fn269 (fam ξ L k ϖ) (univ.image (eq21 q)) ≤ halfPerimeter (absInlFalse ξ (L + k q 1)) := le_halfPerimeter2 fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (fam_eq_absInl_add hk v).symm⟩
  have h2 : halfPerimeter (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (absInlFalse ξ (L + k q 1))) ≤
      fn269 (fam ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (eq21 q)) := halfPerimeter_le fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, fam_inl_false_inr⟩, ⟨eq21 q v, by simp, fam_eq_absInl_add hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [halfPerimeter_zero_eq_add hH, abs_neg, abs_of_nonneg hk.zero_le29] at edge
  linarith

private theorem integralZero_sub_one_sub (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : BoxSubLe k q ϖ) (hL : 0 < L) :
    integralZeroRange k - k q 1 - halfPerimeter k * (Y / L) ^ 2 - halfPerimeter k * (ϖ / L) ≤
      fn269 (fam ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (eq21 q))) -
        fn269 (fam ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (eq21 q)) := by
  have : Nonempty A := ⟨q⟩
  have h6 : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → Plane := Function.update (absInlFalse ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.zero_le29
  have h8 : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := halfPerimeter_option_eq_gt base (fun a => k a + -k q) (δ := halfPerimeter k) (hL.trans_le h6) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, absInlFalse, hϖ, hY, hξ, h8, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, halfPerimeter_eq_mul_range2]
      exact dist_le_mul3 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : fn269 (fam ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (eq21 q)) ≤
      halfPerimeter fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := le_halfPerimeter2 fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, fam_inl_false_inr]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [fam_eq_absInl_add hk]
      by_cases fn94 : v = .inl true
      exacts [⟨none, by rw [fn94]; rfl⟩, ⟨some v, Function.update_of_ne fn94 ..⟩]
  have h2 : halfPerimeter (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      fn269 (fam ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (eq21 q))) := halfPerimeter_le fun i => by
    rcases i with v | a
    · by_cases fn94 : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [fam_inl_false_inr, fn94]; simp [base]⟩
      · exact ⟨eq21 q v, by simp, (fam_eq_absInl_add hk v).trans (Function.update_of_ne fn94 ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [fam, hat, absInlFalse, hk.right]
      ring
  have hV := zero_le_halfPerimeter k
  have hH := hL.trans_le h6
  have e1 : halfPerimeter k * (Y / (L + k q 1)) ^ 2 ≤ halfPerimeter k * (Y / L) ^ 2 := by gcongr
  have e2 : halfPerimeter k * (ϖ / (L + k q 1)) ≤ halfPerimeter k * (ϖ / L) := by gcongr
  rw [integralZero_eq_gt_add, PiLp.neg_apply] at top
  linarith

private theorem defSum_absInl_add_one_add_div_mul (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) (hk : BoxSubLe k q ϖ) (hL : 0 < L) :
    G.val (defSumLogStruct T (absInlFalse ξ (L + k q 1))) + ϖ / 2 * logAbsExists T (.inl false) +
        (integralZeroRange k - k q 1 - halfPerimeter k * (Y / L) ^ 2 - halfPerimeter k * (ϖ / L)) * logAbsExists T (.inl true) ≤
      eqGtDefImpSetoid G (fn22 T) (fam ξ L k ϖ) (eq9 (fn203 T) {.inl true}ᶜ (fn203 T (.inl false))) := by
  let := smulEqGt h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (eq21 q)
  have hS : ∀ v, eq21 q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (NeZeroImp T) := fun p => if p ∈ S then fn203 T p.1 else ⊤
  have hκ : ∀ v, κ (eq21 q v) = fn203 T v := fun v => (ite_eq_left (hS v)).trans (by rw [one_eq8])
  have hinv : ∀ p, ImpSmulDef Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [letI9 h _, impSmul_top_setoid]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => eq239 fun v => hκ v ▸ hx (eq21 q v)
  have start : eqGtDefImpSetoid G (fn22 T) (absInlFalse ξ (L + k q 1)) (fn203 T) ≤ eqGtDefImpSetoid G (fn22 T) (fam ξ L k ϖ) κ :=
    eqGt_le_eqGt G _ fun v => .inr ⟨eq21 q v, fam_eq_absInl_add hk v, (hκ v).le⟩
  have corner := eqGt_add_union_sub G (fam ξ L k ϖ) (letI8 h) (ne_zero22 h.ne) hinv hsep
    (letI9 h (.inl false)) (letI6 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := fn137 κ {(.inl false, .inr 0)} (fn203 T (.inl false))
  have top := eqGt_add_union_sub G (fam ξ L k ϖ) (κ := κ') (letI8 h) (ne_zero22 h.ne)
    (ImpSmulDef.fn137 hinv (letI9 h _) _) (fun x x' hx => hsep x x' fun p => le117 κ _ _ p (hx p))
    (letI9 h (.inl true)) (letI6 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (eq219 κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((le117 ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := eqGt_le_eqGt5 G (fn22 T) (fam ξ L k ϖ) (κ := eq9 (fn203 T) {.inl true}ᶜ (fn203 T (.inl false)))
    (κ' := fn137 κ' (univ.image fun a => (.inl true, .inl a)) (fn203 T (.inl true))) fun p => by
      refine le137 (le137 ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [eq9, eq21, inl_false_le_inr h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, eq9]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← logAbs_eq] at corner top
  rw [defSum_eq_eqGt]
  linarith [mul_le_mul_of_nonneg_right (div_le_fam_inl (fun e => (h.range e).1) hk hL.le) (zero_le_logAbs T (.inl false)),
    mul_le_mul_of_nonneg_right (integralZero_sub_one_sub h.range h.zeroLe4 hk hL) (zero_le_logAbs T (.inl true))]

theorem defSum_absInl_add_one (h : NeZeroLe T ξ Y Γ ρ) (G : Flat) (hk : BoxSubLe k q ϖ) (hL : 0 < L) :
    G.val (defSumLogStruct T (absInlFalse ξ (L + k q 1))) + integralMulRange k * logAbsExists T (.inl false) +
        (integralZeroRange k - k q 1 - halfPerimeter k * (Y / L) ^ 2 - halfPerimeter k * (ϖ / L)) * logAbsExists T (.inl true) ≤
      G.val (defSumLogStruct (sumEqOne T A) fun p => absInlFalse ξ L p.1 + k p.2) := by
  linarith [eqGt_fam_inl_true (L := L) h G hk, defSum_absInl_add_one_add_div_mul h G hk hL]

end CoreLib.Networks.NSFn3

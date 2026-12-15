module

public import Support.Fn.EqGtInlLemmaImp

@[expose] public section

open Finset NSAux31 fn3

namespace CoreLib.NSComapImpZero

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure Struct64 (φ : FinFintypeImpAttributeFin K V → ℝ) (𝒲 : Set (FinFintypeImpAttributeFin K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (mulFinFintypeEq (sumImpProd f w.1.f)) ≤ w.2

noncomputable def lift (φ : FinFintypeImpAttributeFin K V → ℝ) (𝒲 : Set (FinFintypeImpAttributeFin K (V ⊕ J) × ℝ)) (U : FinFintypeImpAttributeFin K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (mulFinFintypeEq (sumImpProd f (tensorProd U.f w.1.f))) / w.2}

variable {φ : FinFintypeImpAttributeFin K V → ℝ} {𝒲 : Set (FinFintypeImpAttributeFin K (V ⊕ J) × ℝ)}

theorem Struct64.small (hw : Struct64 φ 𝒲) (h : Struct14 φ) (U : FinFintypeImpAttributeFin K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (mulFinFintypeEq (sumImpProd f (tensorProd U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := existsImp_sumImp ((hU.mul (ExistsImpEq.aux37 w.1.f)).trans (ExistsImpEq.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.eq52 hf).trans (hw.le w hm f')

theorem Struct64.mul_one_le (hw : Struct64 φ 𝒲) (h : Struct14 φ) (U : FinFintypeImpAttributeFin K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (mulFinFintypeEq (sumImpProd f (tensorProd U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.sum_le7 (fun y => sumImpProd f (tensorProd (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (mulFinFintypeEq fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [sumImpProd, tensorProd]
    rw [sum_comm]
    simp
  · convert existsImp_eq_gt_eq U.f y (1 : FinFintypeImpAttributeFin K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem Struct64.lift_le_lift_le (hw : Struct64 φ 𝒲) (U : FinFintypeImpAttributeFin K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (mulFinFintypeEq (sumImpProd f (tensorProd U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem Struct64.fn41 (hw : Struct64 φ 𝒲) (h : Struct14 φ) : MonoImpLe (lift φ 𝒲) where
  mono S T H := hw.lift_le_lift_le _ fun w hm f => by
    obtain ⟨f', hf⟩ := existsImp_sumImp (H.mul (ExistsImpEq.aux37 w.1.f)) f
    exact (h.eq52 hf).trans (hw.mul_one_le h T hm f')
  add X _ F G := hw.lift_le_lift_le _ fun w hm f => by
    have : sumImpProd f (tensorProd (F + G) w.1.f) = sumImpProd f (tensorProd F w.1.f) + sumImpProd f (tensorProd G w.1.f) :=
      funext fun x => by simp [sumImpProd, tensorProd, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (mulFinFintypeEq t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.mul_one_le h (mulFinFintypeEq F) hm f, hw.mul_one_le h (mulFinFintypeEq G) hm f]
  zero X _ := by
    refine le_antisymm (hw.lift_le_lift_le _ fun w hm f => ?_) ?_
    · have : sumImpProd f (tensorProd (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [sumImpProd, tensorProd]
      exact le_trans (le_of_eq (congrArg (fun t => φ (mulFinFintypeEq t)) this)) (by simp [h.zero])
    · simpa using (h.zero_le29 _).trans (hw.mul_one_le h _ hw.one 0)

theorem Struct64.lift_one_eq_one (hw : Struct64 φ 𝒲) (h : Struct14 φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_le_lift_le _ fun w hm f => by simpa using hw.small h 1 (ExistsImpEq.aux37 _) hm f) ?_
  have := hw.mul_one_le h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.one_le15 _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem Struct64.lift_one_mul_le (hw : Struct64 φ 𝒲) (h : Struct14 φ) {w} (hm : w ∈ 𝒲) (U : FinFintypeImpAttributeFin K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le_lift_le _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := existsImp_sumImp (S := tensorProd (tensorProd w.1.f U.f) w'.1.f)
    (T := tensorProd (tensorProd (1 : FinFintypeImpAttributeFin K (V ⊕ J)).f U.f) (tensorProd w.1.f w'.1.f))
    (ExistsImpEq.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.eq52 hf).trans ((hw.mul_one_le h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem Struct64.lift_mulFin_eqGt_mul (hw : Struct64 φ 𝒲) (h : Struct14 φ) (T : FinFintypeImpAttributeFin K V) (U : FinFintypeImpAttributeFin K (V ⊕ J)) :
    lift φ 𝒲 (mulFinFintypeEq (eqGtInlLemmaImp J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le_lift_le _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := existsImp_sumImp (T := tensorProd (eqGtInlLemmaImp J T.f) (tensorProd (1 * U).f w.1.f)) (S := tensorProd (tensorProd (eqGtInlLemmaImp J T.f) U.f) w.1.f)
    (ExistsImpEq.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.eq52 hf).trans ?_
  rw [sumImp_tensorProd_eqGt_eq, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.mul_one_le h _ hm _) (h.zero_le29 _)

theorem Struct64.mul_lift_one_mul (hw : Struct64 φ 𝒲) (h : Struct14 φ) (T : FinFintypeImpAttributeFin K V) (U : FinFintypeImpAttributeFin K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (mulFinFintypeEq (eqGtInlLemmaImp J T.f) * U) := by
  classical
  rcases (h.zero_le29 T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.fn41 h).zero_le29 _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (mulFinFintypeEq t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.lift_le_lift_le _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := existsImp_sumImp (S := tensorProd (eqGtInlLemmaImp J T.f) (tensorProd (1 * U).f w.1.f)) (T := tensorProd (tensorProd (eqGtInlLemmaImp J T.f) U.f) w.1.f)
    (ExistsImpEq.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.eq52 hf).trans (hw.mul_one_le h (mulFinFintypeEq (eqGtInlLemmaImp J T.f) * U) hm f')
  rw [sumImp_tensorProd_eqGt_eq, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem Struct64.of_exists_finFintype (hw : Struct64 φ 𝒲) (h : Struct14 φ) : ∃ φ' : FinFintypeImpAttributeFin K (V ⊕ J) → ℝ, Struct14 φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : FinFintypeImpAttributeFin K V, φ' (mulFinFintypeEq (eqGtInlLemmaImp J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.fn41 h).fn287 (hw.lift_one_eq_one h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : FinFintypeImpAttributeFin K V, r = (φ T, 1, 1, mulFinFintypeEq (eqGtInlLemmaImp J T.f)) ∨
      r = (1, mulFinFintypeEq (eqGtInlLemmaImp J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.lift_one_mul_le h hm U, hw.mul_lift_one_mul h T U, hw.lift_mulFin_eqGt_mul h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem existsImp_eqGt_sumImp {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : ExistsImpEq (eqGtInlLemmaImp J (sumImpProd f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, fn94⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right fn94), zero_mul]

end CoreLib.NSComapImpZero

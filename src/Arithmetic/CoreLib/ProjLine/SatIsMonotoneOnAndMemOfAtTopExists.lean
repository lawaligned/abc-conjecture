module

public import Arithmetic.CoreLib.ProjLine.SubERealTheorem

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace NSAnd6

structure And3 (x : Pred36 Λ M) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (ε : ℝ) : Prop where
  fin : 𝔟.BddAboveRangeEq
  imp2 : spread x (Pred36.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.fn179 / Λ.Q f ≤ x.fn179.toReal + ε

theorem And3.mono {x : Pred36 Λ M} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε ε' : ℝ} (h : And3 x f 𝔟 ε) (le : ε ≤ ε') : And3 x f 𝔟 ε' :=
  ⟨h.fin, h.imp2.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem And3.pull {x : Pred36 Λ M} {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {ε : ℝ} (h : And3 x f 𝔟 ε) : And3 x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.pull_eq3 Λ).2.1.2 h.fin
  imp2 := by rw [Pred36.gen_add_one_pull f h.fin]; exact h.imp2
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [Struct34.Q, pow_succ']
    rw [(𝔟.pull_eq3 Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem and12 {x : Pred36 Λ M} (hx : x.fn179 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, And3 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, imp2, dg⟩ := Pred36.aux85 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, imp2.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (Pred36.spread_le_iff_spread x (Pred36.gen Λ f₀ 𝔟 imp2.1) ε).2 imp2.2

omit [Infinite K] in
theorem gen_const_one_eq (f : ℕ) (S : M.Sub Unit) (h) : (Pred36.gen Λ f (SatIsSaturatedNamespace.const S) h).1 = fun _ => S :=
  funext fun _ => SatIsSaturatedNamespace.const_eq S _

theorem and_const (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : And3 (Pred36.fn274 Λ S) f (SatIsSaturatedNamespace.const S) ε where
  fin := (SatIsSaturatedNamespace.const_bddAbove_and_const S).1
  imp2 := by rwa [show Pred36.gen Λ f (SatIsSaturatedNamespace.const S) _ = Pred36.fn274 Λ S from Subtype.ext (gen_const_one_eq f S _), spread_eq_zero]
  dg := by rw [(SatIsSaturatedNamespace.const_bddAbove_and_const S).2, Pred36.eqZero2]; simpa using hε

theorem toReal_sub_le_div {x : Pred36 Λ M} (hx : x.fn179 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.BddAboveRangeEq),
    spread x (Pred36.gen Λ f 𝔡 h) ≤ η → x.fn179.toReal - ε ≤ 𝔡.fn179 / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : SatIsSaturatedNamespace M), 0 ≤ 𝔡.fn179 / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.zero_le60 (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.fn179.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.fn179.toReal - ε) < x.fn179 := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h imp2 => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (Pred36.spread_le_iff_spread x (Pred36.gen Λ f 𝔡 h) η).1 imp2⟩)

theorem aux290 {x y : Pred36 Λ M} (le : y ≤ x) (hx : x.fn179 ≠ ∞) (hy : y.fn179 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, And3 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, And3 y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := toReal_sub_le_div hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (and12 hy hδ).mono fun f ⟨𝔟, h6⟩ 𝔠 h8 => ?_⟩
  have both := spread_add_spread_le_spread_add_spread y (Pred36.gen Λ f 𝔟 h6.fin) x (Pred36.gen Λ f 𝔠 h8.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← Pred36.gen_aux_eq_gen, ← Pred36.gen_eq_gen] at both
  have auxLeLiftAuxAbs := h6.imp2
  have field69 := h8.imp2
  refine ⟨𝔟.aux41 𝔠, fun _ => inf_le_right, h6.fin.aux41 h8.fin, ?_, ?_⟩
  · linarith [zero_le_spread2 x (Pred36.gen Λ f (𝔟.fn251 𝔠) (h6.fin.fn251 h8.fin))]
  · have join := env f _ (h6.fin.fn251 h8.fin)
      (by linarith [zero_le_spread2 y (Pred36.gen Λ f (𝔟.aux41 𝔠) (h6.fin.aux41 h8.fin))])
    have sub := div_le_div_of_nonneg_right (SatIsSaturatedNamespace.drop h6.fin h8.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [h6.dg, h8.dg]

theorem satIs_monotoneOn_and_mem (s : Finset (Pred36 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (Pred36 Λ M))) (hs : ∀ x ∈ s, x.fn179 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : Pred36 Λ M → SatIsSaturatedNamespace M, MonotoneOn F s ∧ ∀ x ∈ s, And3 x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : Pred36 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => SatIsSaturatedNamespace.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.fn179 ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have h9 : IsChain (· ≤ ·) (s : Set (Pred36 Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (eq179 h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : Pred36 Λ M, x.fn179 ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : Pred36 Λ M → SatIsSaturatedNamespace M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, And3 x f (F x) δ) → ∃ 𝔠, And3 x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨Pred36.fn274 Λ ⊤, by simp [Pred36.eqZero2], le_top.trans Pred36.top_sub_unit_eq.ge,
          fun f δ F hδ _ _ => ⟨_, and_const f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := aux290 le hx (hs y (by simp)) hε
    filter_upwards [ext, ih h9 hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, h8, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, h10, h6⟩ := ext 𝔠 h8
    have eq23 : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [eq23 b hb', Function.update_self]; exact h10.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [eq23 a ha', eq23 b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [eq23 a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem le_const_top (𝔟 : SatIsSaturatedNamespace M) : 𝔟 ≤ SatIsSaturatedNamespace.const ⊤ := fun e => le_top.trans (SatIsSaturatedNamespace.const_top_sub_unit e).ge
omit [Infinite K] in
theorem const_bot_le (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace.const ⊥ ≤ 𝔟 := fun e => (SatIsSaturatedNamespace.const_bot_sub_unit e).le.trans bot_le

theorem satIs_monotoneOn_and_mem_of_atTop_exists (s : Finset (Pred36 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (Pred36 Λ M)))
    (hs : ∀ x ∈ s, x.fn179 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : Pred36 Λ M → SatIsSaturatedNamespace M, MonotoneOn F s ∧
      (∀ x ∈ s, And3 x f (F x) ε) ∧ F ⊤ = SatIsSaturatedNamespace.const ⊤ ∧ F ⊥ = SatIsSaturatedNamespace.const ⊥ := by
  classical
  filter_upwards [satIs_monotoneOn_and_mem s chain hs hε] with f ⟨F, mono, good⟩
  let G : Pred36 Λ M → SatIsSaturatedNamespace M := fun x => if x = ⊤ ∨ x = ⊥ then SatIsSaturatedNamespace.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = SatIsSaturatedNamespace.const ⊤ := by simp [G, Pred36.top_pred_one_eq]
  have bot : G ⊥ = SatIsSaturatedNamespace.const ⊥ := by simp [G, Pred36.bot_pred_one_eq]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact le_const_top _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact const_bot_le _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← Pred36.top_sub_unit_eq]; exact and_const f ⊤ hε.le
      · rw [bot, ← Pred36.bot_sub_unit_eq]; exact and_const f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end NSAnd6
end ProjLine
end CoreLib

module

public import Arithmetic.CoreLib.ModP.Eqv

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq20
open MetricCone Convexity VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

structure ExistsImpEq (X P₀ : VecImpCovec a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → VecImpCovec a
  Q : ℝ → VecImpCovec a
  zeroAnd : ZeroAndZero P₀ X
  base : ∀ t ∈ D, ZeroAndZero (E t) X
  memZeroAnd : ∀ t ∈ D, ZeroAndZero (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, ZeroAndZero (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  neImpImp : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → eq63 (E s) (E t) = eq63 (E s) (E s)
  bot : ∀ t ∈ D, t < lo → eq63 (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, Eq4 P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace ExistsImpEq
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : VecImpCovec a} {lo : ℝ} {D : Set ℝ} (R : ExistsImpEq X P₀ lo D)
theorem le169 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : eq63 (R.E s) (R.E s) ≤ eq63 (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).le246 (R.compat s hs t ht) (zeroAnd13 _)
  rwa [R.neImpImp s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem zeroAnd3 {t} (ht : t ∈ D) {W} (h₀ : ZeroAndZero P₀ W) (h : ZeroAndZero (R.E t) W) : ZeroAndZero (R.Q t) W :=
  (R.sum t ht).zeroAnd11 h₀ (zeroAnd_smul h _)

theorem aux342 {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, ZeroEq (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, ZeroAndZero (R.E (u k)) W) → ZeroAndZero Y W := by
  let G : ℕ → ℝ := fun k => eq63 (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.le169 (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact zero_le59 _⟩
  have h6 : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [dist_zero_pow_eq, R.neImpImp _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := aux363 _ (fun m k => R.compat _ (hD m) _ (hD k)) h6
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem continuousWithinAt_eq_gt_ici (hD : Dense D) : ∃ R' : ExistsImpEq X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => eq63 (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu x2 hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE x3 using fun t => R.aux342 (hu t).antitone fun k => (x2 t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (x2 t k).2
  have h6 : ∀ t k, t < u t k := fun t k => (x2 t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have h8 : ∀ t, ∀ d ∈ D, ZeroAndZero (E t) (R.E d) := fun t d hd => x3 t _ fun k => R.compat _ (uD t k) d hd
  have h9 : ∀ s t, ZeroAndZero (E s) (E t) := fun s t => x3 s _ fun k => (h8 t _ (uD s k)).symm
  have c₀ : ∀ t, ZeroAndZero (E t) P₀ := fun t => x3 t _ fun k => R.memZeroAnd _ (uD t k)
  have memOneZeroOneUpperEnd : ∀ t m k, ZeroAndZero (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    aux175 ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (memOneZeroOneUpperEnd t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => zeroAnd13 _) (hE t) (eq_gt9 _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    aux175 (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (h6 t k).le)) (fun _ _ => zeroAnd13 _)
      (fun _ k => R.compat d hd _ (uD t k)) (memOneZeroOneUpperEnd t) (eq_gt9 _) (hE t)
  have h10 : ∀ t, ∀ d ∈ D, t < d → eq63 (E t) (R.E d) = eq63 (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).eq63 _) ((hE t).eq519.congr'
      ((ev h).mono fun k hk => (R.neImpImp _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → eq63 (E t) (E t) ≤ eq63 (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).eq519 ((ev h).mono fun k hk => R.le169 (uD t k) hd hk.le)
  have hs : ∀ t, ZeroAndZero P₀ (((p : ℝ≥0) - 1) • E t) := fun t => zeroAnd_smul2 (c₀ t).symm _
  have hQ : ∀ t, ZeroEq (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    zeroEq3 (fun k => R.sum _ (uD t k)) (box3 _) (eq_gt9 _) (eq_gt_smul2 tendsto_const_nhds (hE t))
  have h11 : ∀ t k, ZeroAndZero (R.Q (u t k)) X := fun t k => R.zeroAnd3 (uD t k) R.zeroAnd (R.base _ (uD t k))
  have h14 : ∀ t m k, ZeroAndZero (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.zeroAnd3 (uD t m) (R.zeroAnd3 (uD t k) (zeroAnd13 _) (R.memZeroAnd _ (uD t k))).symm
      (R.zeroAnd3 (uD t k) (R.memZeroAnd _ (uD t m)).symm (memOneZeroOneUpperEnd t k m)).symm
  let R' : ExistsImpEq X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      zeroAnd := R.zeroAnd
      base := fun t _ => x3 t _ fun k => R.base _ (uD t k)
      memZeroAnd := fun t _ => c₀ t
      compat := fun s _ t _ => h9 s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.aux37 _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (h9 s t)
      neImpImp := fun s _ t _ h => by
        have := (hE t).eq63 (E s)
        simp only [eq535 _ (E s), h10 s _ (uD t _) (h.trans_lt (h6 t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (zero_le59 _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (h6 t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => box3 _
      lower := fun t _ =>
        aux175 (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (zeroAnd13 X).smul _ _)
          (fun _ k => zeroAnd_smul (h11 t k).symm _) (h14 t)
          (eq_gt_smul2 ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (eq_gt9 X)) (hQ t)
      upper := fun t _ h =>
        aux175 (.of_forall fun k => R.upper _ (uD t k) (h.trans (h6 t k).le)) (h14 t)
          (fun m _ => zeroAnd_smul2 (h11 t m) _) (fun _ _ => (zeroAnd13 X).smul _ _) (hQ t)
          (eq_gt_smul2 ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (eq_gt9 X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.le169 trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).eq519.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (h6 t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end ExistsImpEq

end CoreLib.ModP.NSEq20

module

public import Arithmetic.CoreLib.ProjLine.TendstoEqGtCofiniteAux

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSAddEqAdd
open ModularVal
variable {K : Type} [Field K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem gtZero_eq_gt3 (S : M.Sub Unit) : GtZeroExistsDefPred Λ fun _ => S := by
  have e : (SatIsSaturatedNamespace.const S).at Λ 0 = fun _ => S := funext fun s => SatIsSaturatedNamespace.const_eq S _
  exact e ▸ Pred36.gtZero13 (SatIsSaturatedNamespace.const_bddAbove_and_const S).1 0

theorem strictMono_pred_imp : StrictMono (Pred36.fn262 : Pred36 Λ M → ℝ) := fun x y h => by
  have hle : x.fn262 ≤ y.fn262 := le79 (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (Pred36.ext fun s => eq179 (h.le s) ?_)
  rw [eq66, eq66, e]

theorem gtZero4 {g : OnePoint K → M.Sub Unit} {a : ℕ → Pred36 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).fn262) atTop (𝓝 (val (g s))))
    (h : ∀ n s, spread (g s) ((a n).1 s) = |val (g s) - (a n).fn262|) : GtZeroExistsDefPred Λ g := gtZero2 fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).fn262|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem le_and_tendsto_eq_gt_atTop (a : ℕ → Pred36 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).fn262) atTop (𝓝 b.fn262) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).fn262) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [eq66] using ValLattice.tendsto_eq_gt_atTop_iSup (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, gtZero4 lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [spread_eq_spread2, spread_eq_sub (le n s), ← eq66 (a n) s, abs_of_nonneg (sub_nonneg.2 (le79 (le n s)))]

theorem le_and_tendsto_eq_gt_atTop2 (a : ℕ → Pred36 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).fn262) atTop (𝓝 b.fn262) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).fn262) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [eq66] using ValLattice.tendsto_eq_gt_atTop_iInf (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, gtZero4 lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [spread_eq_sub (le n s), ← eq66 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le79 (le n s)))]

theorem tendsto_eq_gt_cofinite {c : Pred36 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => spread (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.fn262) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← eq66 c s]
    exact abs_sub_abs_le3 _ _) h)

private theorem rel_le_spread {L : Type*} [Lattice L] [ModularVal L] (a b : L) : rel a b ≤ spread a b := by
  linarith [spread_eq_rel_add a b, zero_le_rel b a]

variable [Infinite K]

section Sec62
variable {𝔞 𝔟 : SatIsSaturatedNamespace M} (ha : 𝔞.BddAboveRangeEq) (hb : 𝔟.BddAboveRangeEq) (f : ℕ)
include ha hb

theorem tendsto_eq_gt_spread_aux_cofinite_zero :
    Tendsto (fun s => spread ((𝔞.aux41 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.aux41 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (SatIsSaturatedNamespace.le244 (SatIsSaturatedNamespace.le_iff_le7.2 fun _ => inf_le_left) _) (SatIsSaturatedNamespace.le244 (SatIsSaturatedNamespace.le_iff_le7.2 fun _ => inf_le_right) _)
  simpa only [spread_eq_sub (le _), eq333, sub_self] using
    (tendsto_eq_gt_cofinite_aux (Λ := Λ) ha hb f).sub_const (𝔞.aux41 𝔟).fn262

theorem tendsto_eq_gt_spread_cofinite_zero :
    Tendsto (fun s => spread ((𝔞.fn251 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.fn251 𝔟).at Λ f s := fun s =>
    sup_le (SatIsSaturatedNamespace.le244 SatIsSaturatedNamespace.le270 _) (SatIsSaturatedNamespace.le244 SatIsSaturatedNamespace.le266 _)
  have e : ∀ s, spread ((𝔞.fn251 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.aux41 𝔟).fn262 := fun s => by
    have := modular (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [eq333, eq333] at this
    rw [spread_eq_spread2, spread_eq_sub (le s), eq333]
    linarith [SatIsSaturatedNamespace.add_aux_eq_add ha hb]
  simpa only [e, sub_self] using (tendsto_eq_gt_cofinite_aux (Λ := Λ) ha hb f).sub_const (𝔞.aux41 𝔟).fn262
end Sec62

theorem tendsto_eq_gt_spread3 (x y : Pred36 Λ M) : ∃ m : Pred36 Λ M, Tendsto (fun s => spread (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  eq146 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := one_and_one x y (ε := ε / 3) (by positivity)
    refine ⟨Pred36.gen Λ f _ (ha.1.aux41 hb.1), ?_⟩
    filter_upwards [(tendsto_eq_gt_spread_aux_cofinite_zero (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := le_add18 ((𝔞.aux41 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := spread_le_spread_add_spread2 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [spread_eq_spread2] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem eq_gt8 (x y : Pred36 Λ M) : ∃ j : Pred36 Λ M, Tendsto (fun s => spread (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  eq146 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := one_and_one x y (ε := ε / 3) (by positivity)
    refine ⟨Pred36.gen Λ f _ (ha.1.fn251 hb.1), ?_⟩
    filter_upwards [(tendsto_eq_gt_spread_cofinite_zero (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := le_add18 ((𝔞.fn251 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := spread_le_spread_add_spread (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [spread_eq_spread2] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem isGLB {x y m : Pred36 Λ M} (h : Tendsto (fun s => spread (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => le109 h fun s => (rel_le_rel3 _ ?_).trans (rel_le_spread _ _),
    fun w hw => le109 h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [spread_eq_spread2]
    exact (rel_le_rel7 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (rel_le_spread _ _)

theorem isLUB4 {x y j : Pred36 Λ M} (h : Tendsto (fun s => spread (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => le109 h fun s => ?_,
    fun w hw => le109 h fun s => (rel_le_rel3 _ ?_).trans (rel_le_spread _ _)⟩
  · rw [spread_eq_spread2]
    refine (rel_le_rel7 ?_ _).trans (rel_le_spread _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendsto_eq_gt_spread_one_cofinite_zero {x y m : Pred36 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => spread (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := tendsto_eq_gt_spread3 x y
  rwa [h.unique (isGLB hm)]

theorem tendsto_eq_gt_spread5 {x y j : Pred36 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => spread (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := eq_gt8 x y
  rwa [h.unique (isLUB4 hj)]

theorem add_eq_add18 {x y j m : Pred36 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.fn262 + m.fn262 = x.fn262 + y.fn262 := by
  have h := (tendsto_eq_gt_cofinite (tendsto_eq_gt_spread5 hj)).add (tendsto_eq_gt_cofinite (tendsto_eq_gt_spread_one_cofinite_zero hm))
  simp only [modular, eq66] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem isLUB3 (S : Set (Pred36 Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : Pred36 Λ M => (eq_gt8 x y).imp fun _ => isLUB4
  choose m hm using fun x y : Pred36 Λ M => (tendsto_eq_gt_spread3 x y).imp fun _ => isGLB
  let : Lattice (Pred36 Λ M) :=
    { (inferInstance : PartialOrder (Pred36 Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (Pred36 Λ M) :=
    { top := ⟨_, gtZero_eq_gt3 ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, gtZero_eq_gt3 ⊥⟩, bot_le := fun _ _ => bot_le }
  let : ModularVal (Pred36 Λ M) :=
    ⟨Pred36.fn262, fun x y => add_eq_add18 (hj x y) (hm x y), strictMono_pred_imp, fun a h _ => le_and_tendsto_eq_gt_atTop a h, fun a h _ => le_and_tendsto_eq_gt_atTop2 a h⟩
  exact isLUB2 S

end NSAddEqAdd
end ProjLine
end CoreLib

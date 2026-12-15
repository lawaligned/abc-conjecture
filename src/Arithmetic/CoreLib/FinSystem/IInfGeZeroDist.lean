module

public import Arithmetic.CoreLib.RFiltration.StepLeCompMul
public import Arithmetic.CoreLib.FinSystem.UnivEqGtUnitEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R}
open MetricCone

private theorem bddBelow_range_ge_zero (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem le_or_le {L : Type*} [ValLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace FinAddOne
variable (C : M.FinAddOne) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem inner__eq_inner_2 (x : M.F) : inner_ (C.fn239 x) (C.fn239 V) = inner_ x V :=
  C.inner__eq_inner_9 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem iInf_ge_zero_dist {x : M.F} {A : ℝ≥0} (hx : RFiltration.Eq5 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.fn239 x) (C.fn239 y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (RFiltration.iInf_ge_zero_dist_smul_le_dist (Finset.univ.image g) (2 * A) V x y).trans ?_
  have eqGt5 := fun j a => le_or_le (hg j)
    (RFiltration.step_le_comp_step_or_comp_step (RFiltration.struct45 (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => le_or_le (hg j)
    (RFiltration.step_le_comp_mul _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize RFiltration.comp _ (RFiltration.struct45 (Finset.univ.image g) (2 * A)) V = Z at eqGt5 hX ⊢
  have iso : dist (C.fn239 (y ⊞₂ Z)) (C.fn239 (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    RFiltration.dist_pushforward_eq_dist _ _ _ (C.inner__eq_inner_9 _ hX)
  have box : ∀ z, C.fn239 (z ⊞₂ Z) = C.fn239 z ⊞₂ C.fn239 Z := fun z =>
    C.eq54.unit_eq_unit8 (C.inner__eq_inner_9 z eqGt5)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using dist_dist2 _ (C.fn239 Z) _ (C.fn239 Z)

theorem iInf_ge_zero_dist2 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.fn239 x) (C.fn239 y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.fn239 x) (C.fn239 y) + 2 * dist x (x.aux11 n)) atTop
      (𝓝 (dist (C.fn239 x) (C.fn239 y))) := by
    simpa using ((RFiltration.tendsto_eq_gt_dist_aux_atTop_zero x).const_mul 2).const_add (dist (C.fn239 x) (C.fn239 y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := iInf_ge_zero_dist C hC (RFiltration.aux323 x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.aux11 n) ≤
      ⨅ t : ℝ≥0, dist (x.aux11 n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := dist_dist2 x (t • V) (x.aux11 n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bddBelow_range_ge_zero V x y) t, dist_triangle (x ⊞₂ t • V) (x.aux11 n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.fn239 x) (C.fn239 (x.aux11 n)) ≤ dist x (x.aux11 n) := by
    simpa [FinAddOne.unit_eq_unit6] using C.eq54.lipschitzWith_one_unit.dist_le_mul x (x.aux11 n)
  linarith [dist_triangle_left (C.fn239 (x.aux11 n)) (C.fn239 y) (C.fn239 x)]
end FinAddOne

theorem eq_bot_or_exists {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.FinAddOne) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.fn239 W = C.univEqGtUnitEq v := by
  obtain ⟨n, β, mono, top, eq⟩ := RFiltration.strictMono_and_step_zero_eq_top_and hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    FinAddOne.eq_univEq _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem eq_top_or_eq (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.FinAddOne) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.fn239 V) (C.univEqGtUnitEq v) < ε := by
  obtain ⟨W, fin, steps, imp2⟩ := V.range_step_finite_and_step_eq_top hε
  obtain ⟨C, v, hC, e⟩ := eq_bot_or_exists fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [FinAddOne.unit_eq_unit6] using C.eq54.lipschitzWith_one_unit.dist_le_mul V W) imp2
end FinSystem

end CoreLib

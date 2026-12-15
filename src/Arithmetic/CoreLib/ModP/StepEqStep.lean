module

public import Arithmetic.CoreLib.ModP.OppositeRangeEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {A B : M.Sub Unit}

structure Eq9 (A : M.Sub Unit) (c c' : ProjLine.OppositePair M) : Prop where
  pred5 : RFiltration.Pred37 c.z c.z' A
  pred4 : RFiltration.Pred37 c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace Eq9
variable {c c' : ProjLine.OppositePair M} (h : Eq9 A c c')
include h
theorem symm : Eq9 A c' c := ⟨h.pred4, h.pred5, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : Eq9 A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.pred5.smul _, h.pred4.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [ProjLine.OppositePair.smul, RFiltration.smul_step_step hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SatIsSaturatedNamespace M} (h6 : 𝔟 ≤ SatIsSaturatedNamespace.const A)
include hg h6
private theorem eq511 (R j : ℕ) : 𝔟.fn237 g c.z R j ⊓ A = 𝔟.fn237 g c'.z R j ⊓ A := by
  have fn125 : 𝔟.fn125 g (2 * R + 1) ≤ boxProd fun _ => A := (SatIsSaturatedNamespace.le239 h6 g _).trans_eq (SatIsSaturatedNamespace.const_eq_boxProd_eq_gt A hg _)
  have fn226 : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.fn125 g (2 * R + 1) ⊓ boxProd (fun i => z.step (a i)) =
      𝔟.fn125 g (2 * R + 1) ⊓ boxProd fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← boxProd_eq_boxProd_eq, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans fn125
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.fn125 g (2 * R + 1) ⊓ X).map (coordOf K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : actOn M.W (coordOf K _ j) x = ∑ i, coordOf K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [actOn_eq_sum_smul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_boxProd_one_iff_eq_gt_mem _ x).1 (fn125 hx.1) i)
  rw [SatIsSaturatedNamespace.fn237, SatIsSaturatedNamespace.fn237, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), fn226 c.z, fn226 c'.z]
  simp only [h.z]

private theorem le253 (hR : c.R = c'.R) : 𝔟.fn275 g c ≤ 𝔟.fn275 g c' := by
  have le : 𝔟.fn275 g c ≤ A :=
    (SatIsSaturatedNamespace.le242 c h6).trans_eq ((SatIsSaturatedNamespace.const_eq_unit hg c A).trans (c.unit_eq7 h.pred5))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.fn237 g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.fn237 g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.eq511 hg h6, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem eq415 : 𝔟.fn275 g c = 𝔟.fn275 g c' := by
  let wide : ProjLine.OppositePair M → ℕ → ProjLine.OppositePair M := fun c n => ⟨c.z, c.z', c.R + n, c.opposite2, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.fn275 g (wide c n) = 𝔟.fn275 g c := fun c n =>
    SatIsSaturatedNamespace.eq542 hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : Eq9 A (wide c c'.R) (wide c' c.R) := ⟨h.pred5, h.pred4, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.le253 hg h6 (add_comm _ _)) (H.symm.le253 hg h6 (add_comm _ _))
end Eq9

private theorem ptMatrix_det_ne_zero (s : OnePoint K) : (ptMatrix s).det ≠ 0 := by rw [ptMatrix_det_eq_one]; exact one_ne_zero

variable [Infinite K] {Λ : Struct34 K} (j : ℕ) (s : OnePoint K)

private theorem spread_gen_add_le (x : Pred36 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ModularVal.spread x (Pred36.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, imp2⟩ := x.2 ε hε
  have up : ∀ k, ∃ h8 h', Pred36.gen Λ (k + f) h8 h' = Pred36.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨h8, h', e⟩ := ih
      exact ⟨h8.pull Λ, _, by rw [add_right_comm, Pred36.gen_add_one_pull _ h', e]⟩
  obtain ⟨h8, h', e⟩ := up j
  exact ⟨f, h8, h', e ▸ (Pred36.spread_le_iff_spread _ _ ε).2 imp2⟩

private theorem eq_gen_const_constBdd_one (A : M.Sub Unit) (f : ℕ) : Pred36.fn274 Λ A = Pred36.gen Λ f (.const A) (SatIsSaturatedNamespace.const_bddAbove_and_const A).1 :=
  Pred36.ext fun _ => (SatIsSaturatedNamespace.const_eq A _).symm

private theorem eq549 {c : ProjLine.OppositePair M} (h : RFiltration.Pred37 c.z c.z' A) : Pred36.eq47 j s c (Pred36.fn274 Λ A) = A := by
  rw [eq_gen_const_constBdd_one A (j + 0), Pred36.gen_add_eq_ptMatrix, SatIsSaturatedNamespace.const_eq_unit (ptMatrix_det_ne_zero _)]
  exact (c.smul (Λ.q ^ 0)).unit_eq7 (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem Eq9.eq47 {c c' : ProjLine.OppositePair M} (h : Eq9 A c c') {y : Pred36 Λ M} (hy : y ≤ Pred36.fn274 Λ A) :
    Pred36.eq47 j s c y = Pred36.eq47 j s c' y := by
  refine ModularVal.eq345 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ModularVal.zero_le_spread2 _ _))
  obtain ⟨i, 𝔟, fin, imp2⟩ := spread_gen_add_le j y (half_pos hε)
  have distFrobIterInv : ModularVal.spread y (Pred36.gen Λ (j + i) _ (fin.aux41 (SatIsSaturatedNamespace.const_bddAbove_and_const A).1)) ≤ ε / 2 := by
    rw [Pred36.gen_aux_eq_gen _ fin (SatIsSaturatedNamespace.const_bddAbove_and_const A).1, ← eq_gen_const_constBdd_one, ← inf_eq_left.2 hy]
    exact (ModularVal.spread_le_spread4 _ _ _).trans imp2
  have subLe : ∀ c : ProjLine.OppositePair M, ModularVal.spread (Pred36.eq47 j s c y)
      (Pred36.eq47 j s c (Pred36.gen Λ (j + i) _ (fin.aux41 (SatIsSaturatedNamespace.const_bddAbove_and_const A).1))) ≤ ε / 2 := fun c =>
    (ModularVal.spread_le_spread5 (Pred36.eq47 j s c).monotone (Pred36.eq402 j s c) _ _).trans distFrobIterInv
  have h₁ := subLe c
  have h₂ := subLe c'
  rw [Pred36.gen_add_eq_ptMatrix] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).eq415 (ptMatrix_det_ne_zero _) fun _ => inf_le_right] at h₁
  rw [ModularVal.spread_eq_spread2] at h₂
  linarith [ModularVal.le_add18 (Pred36.eq47 j s c y) _ (Pred36.eq47 j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem eq432 {c : ProjLine.OppositePair M} (hAB : A ⊓ B = ⊥) (hA : RFiltration.Pred37 c.z c.z' A) (hB : RFiltration.Pred37 c.z c.z' B)
    {x : Pred36 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    Pred36.eq47 j s c x ⊓ A = Pred36.eq47 j s c (x ⊓ Pred36.fn274 Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← ModularVal.modular, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), ValLattice.val_bot, add_zero]
  have sum : val x = val (x ⊓ Pred36.fn274 Λ A) + val (x ⊓ Pred36.fn274 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((Pred36.tendsto_eq_gt5 x (Pred36.fn274 Λ A)).add (Pred36.tendsto_eq_gt5 x (Pred36.fn274 Λ B))).congr fun t => ?_)
    rw [← Pred36.eq66 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, RFiltration.Pred37 c.z c.z' A → Pred36.eq47 j s c (x ⊓ Pred36.fn274 Λ A) ≤ A := fun hA =>
    ((Pred36.eq47 j s c).monotone inf_le_right).trans_eq (eq549 j s hA)
  have split : Pred36.eq47 j s c (x ⊓ Pred36.fn274 Λ A) ⊔ Pred36.eq47 j s c (x ⊓ Pred36.fn274 Λ B) = Pred36.eq47 j s c x :=
    ModularVal.eq179
      (sup_le ((Pred36.eq47 j s c).monotone inf_le_left) ((Pred36.eq47 j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), Pred36.eq402, Pred36.eq402, Pred36.eq402, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem step_eq_step12 {e c c' : ProjLine.OppositePair M} (ξ : DefEqEq Λ M) (hξ : ∀ t, RFiltration.Pred64 e.z e.z' (ξ.eq20 t))
    (hc : RFiltration.Pred64 e.z e.z' c.z ∧ RFiltration.Pred64 e.z e.z' c.z') (hc' : RFiltration.Pred64 e.z e.z' c'.z ∧ RFiltration.Pred64 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ fn256 e m = c'.z.step t ⊓ fn256 e m ∧
      c.z'.step t ⊓ fn256 e m = c'.z'.step t ⊓ fn256 e m) (t : ℝ) :
    (ξ.fn275 j s c).step t ⊓ fn256 e m = (ξ.fn275 j s c').step t ⊓ fn256 e m := by
  have k := c.opposite2.pred_and_pred5 e.opposite2 hc.1 hc.2
  have k' := c'.opposite2.pred_and_pred5 e.opposite2 hc'.1 hc'.2
  have H : Eq9 (fn256 e m) c c' :=
    ⟨pred93 c.opposite2 k.1 k.2 m, pred93 c'.opposite2 k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ fn256 e m) ⊔ ((ξ.step t).1 u ⊓ Pred41 e m) := fun u =>
    eq_pred (hξ u t) m
  exact (eq432 j s (pred_eq_bot e m) H.pred5 (pred90 c.opposite2 k.1 k.2 m) split).trans
    ((H.eq47 j s inf_le_right).trans
      (eq432 j s (pred_eq_bot e m) H.pred4 (pred90 c'.opposite2 k'.1 k'.2 m) split).symm)

theorem eq512 {e c c' : ProjLine.OppositePair M} {cs : ℤ → ProjLine.OppositePair M} {k : ℤ → ℤ} (hc : AndStepEq e c cs)
    (hc' : AndStepEq e c' fun m => auxSubAdd (cs m) (k m)) (ξ : DefEqEq Λ M) (hξ : ∀ t, RFiltration.Pred64 e.z e.z' (ξ.eq20 t))
    (hk : ∀ m, RFiltration.Pred64 e.z e.z' (cs m).z ∧ RFiltration.Pred64 e.z e.z' (cs m).z') : ξ.fn275 j s c' = ξ.fn275 j s c := by
  refine RFiltration.ext (funext fun t => eq418 (ξ.pred66 j s c' e.opposite2 hξ hc'.pred5.1 hc'.pred5.2 t)
    (ξ.pred66 j s c e.opposite2 hξ hc.pred5.1 hc.pred5.2 t) fun m _ => ?_)
  rw [step_eq_step12 j s ξ hξ hc'.pred5 (pred_auxSub_and_pred (hk m) _) (hc'.eq m),
    step_eq_step12 j s ξ hξ hc.pred5 (hk m) (hc.eq m), ξ.eq542 j s (cs m) _ (k m) rfl rfl]

end CoreLib.ModP

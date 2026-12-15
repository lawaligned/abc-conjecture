module

public import Arithmetic.CoreLib.NSAbsFinEq.InnerEqSumFin
public import Arithmetic.CoreLib.NSAbsFinEq.DistPowLeMulDistMulNrm
import Arithmetic.CoreLib.NSAbsFinEq.Lemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

namespace ConeActMulAction
open UltrafilterFilterLeAtTopImp NSPred9 L2
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R)

private theorem aux178 {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} (h : fn2 R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : CombImpGe W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.field156 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.eq_sum_eq fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem dist_le5 {𝔭 : fn3} (i1 : 𝔭.IsValid R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → impOmegaImp) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), fn2 R Z ∧ fn2 R Z' ∧ W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z)) ∧
      W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, nrm (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => inner_ (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.dist_le2 i1 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', eqGt5, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.aux178 eqGt5 a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.aux178 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.add_eq7 eqGt5, W.add_eq7 hZ', ← hb] at this

private def zeroOne (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_zeroOne_le_mul_sqrt {X Y : impOmegaImp} {x y} (h : R.LocAndFilterLe ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (zeroOne R.n r)) (W.ζ r X) ≤ R.n * √W.mulDefEqFieldSub := by
  have hF := fn2.aux433 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.eq_gt_one_eq hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.zeroLt7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_pow_eq_sum_fin_sum_fin hF, mul_pow, Real.sq_sqrt (by unfold mulDefEqFieldSub; positivity)]
  simp only [zeroOne, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => sum_fin_sum_fin R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, mulDefEqFieldSub]
  linarith

private def eq4 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def oneElimZeroEqGt (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def oneElimEqGtZeroOne (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => zeroOne n r (α, p.2)) 0

private def aux12 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem mem7 {𝔭 : fn3} {𝔖 r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, aux12 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem pred_aux_oneElim_add_oneElim_inl_zero {𝔭 : fn3} {𝔖 r z} (hr : 0 < r) (hl : W.LeMemAnd 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    Pred64 W 𝔭 (aux12 z r m) (oneElimEqGtZeroOne R.n r m + oneElimZeroEqGt R.n r l) (.inl 0) (.inl 1) (𝔭.eq6 ^ r) := by
  have h := pred_zero_add_one_pow_add_one (a := oneElimEqGtZeroOne R.n r m + oneElimZeroEqGt R.n r l) hl (W.mem7 hl m) (eq4 r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [eq4, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold eq4
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold eq4
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold eq4
    split_ifs with h₀ h₁
    · simp [oneElimEqGtZeroOne, oneElimZeroEqGt, zeroOne, h₀]
    · simp [oneElimEqGtZeroOne, oneElimZeroEqGt]
    · simp [oneElimEqGtZeroOne, oneElimZeroEqGt, zeroOne, show k = r by omega]

private theorem inner__oneElim_eq_sum_fin_sum_fin {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → impOmegaImp} (h : fn2 R Z) (l l' : Fin m) :
    inner_ (W.K Z (oneElimZeroEqGt R.n r l)) (W.K Z (oneElimZeroEqGt R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.inner__eq_sum_fin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ h6 => by simp [oneElimZeroEqGt, h6]) (by simp)]
  split_ifs with hl <;> simp [oneElimZeroEqGt, hl]

private theorem oneElim_eq_comp_inl_zeroOne {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → impOmegaImp} (h : fn2 R Z) :
    W.K Z (oneElimEqGtZeroOne R.n r m) = W.K (Z ∘ .inl) (zeroOne R.n r) :=
  W.field122 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [oneElimEqGtZeroOne])

private theorem locAnd_add_pow_smul_zero_and_zeroOne {𝔭 : fn3} (i1 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.LeMemAnd 𝔭 𝔖 r z) {Z Y : impOmegaImp} (h : R.LocAndFilterLe ![Z, Y] ![z 0, z r]) :
    R.LocAndFilterLe ![Z + (𝔭.eq6 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (zeroOne R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.eq6 ^ r) • Y, Y] (zeroOne R.n r)) := by
  have aux10 : ∀ m : ℕ, ∃ V : Fin m × Fin r → impOmegaImp, R.LocAndFilterLe (Sum.elim ![Z, Y] V) (aux12 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := locAnd_elim_eq_gt h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have hyperfilterDefTheoremImp : ∀ {m : ℕ} (V : Fin m × Fin r → impOmegaImp),
      eq_gt (.inl 0) (.inl 1) (𝔭.eq6 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.eq6 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := aux10 1
    exact hyperfilterDefTheoremImp V ▸ (W.pred_aux_oneElim_add_oneElim_inl_zero hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.dist_le5 i1 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := aux10 (m + 1)
  have hV' := (W.pred_aux_oneElim_add_oneElim_inl_zero hr hl 0 _ hV).1
  have hF := fn2.aux433 hV
  have hF' := fn2.aux433 hV'
  refine ⟨_, inferInstance, _, _, oneElimEqGtZeroOne R.n r (m + 1), oneElimEqGtZeroOne R.n r (m + 1), fun l => oneElimZeroEqGt R.n r l.succ,
    fun l => oneElimZeroEqGt R.n r l.succ, hF, hF', hc _ _ hV (W.mem7 hl _), hc _ _ hV' (W.mem7 hl _),
    W.oneElim_eq_comp_inl_zeroOne hF, by rw [W.oneElim_eq_comp_inl_zeroOne hF', hyperfilterDefTheoremImp], fun l => W.eq129 hF hF' _ ?_, fun l => ?_, fun l l' h6 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [eq_gt]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricSpaceZeroMulAction.nrm_pow_eq, W.inner__oneElim_eq_sum_fin_sum_fin hF, ite_eq_left rfl]
  · exact (W.inner__oneElim_eq_sum_fin_sum_fin hF _ _).trans (ite_eq_right fun e => h6 (Fin.succ_injective _ e))
  · rw [(W.pred_aux_oneElim_add_oneElim_inl_zero hr hl l.succ _ hV).2, dist_self]

theorem dist_add_pow_smul_le_mul_sqrt {𝔭 : fn3} (i1 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.LeMemAnd 𝔭 𝔖 r z)
    {Z Y : impOmegaImp} (h : R.LocAndFilterLe ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.eq6 ^ r) • Y))) ≤ 2 * R.n * √W.mulDefEqFieldSub := by
  obtain ⟨h', e⟩ := W.locAnd_add_pow_smul_zero_and_zeroOne i1 hc hr hl h
  have d := (W.distLeDist 𝔭 _ _ i1).trans (W.dist_zeroOne_le_mul_sqrt h r)
  have d' := (W.distLeDist 𝔭 _ _ i1).trans (W.dist_zeroOne_le_mul_sqrt h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.eq6 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (zeroOne R.n r)))]

private theorem eqFilter_unit_eq_gt {Z Y : impOmegaImp} (eqGt5 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, Y i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (Y i)))) :
    R.EqFilterEqGt Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => zero_le_iSup3 _ _) fun i => ?_
  have := iSup_map_le_iSup (eqGt12.map fun ω => (Z i ω, Y i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable2 (eqGt5 i)).prodMk (measurable2 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable2 (hY i))] at this

private theorem locAnd3 {X Y : impOmegaImp} {x y} (hX : R.Pred45 X x) (hY : R.Pred45 Y y)
    (h : R.EqFilterEqGt Y fun _ : Unit => X) : R.LocAndFilterLe ![X, Y] ![x, y] := by
  have := (LocAndFilterLe.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem dist_add_pow_smul {𝔭 : fn3} (i1 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) {Z Y : impOmegaImp}
    (eqGt5 : R.Pred45 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, Y i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (Y i))))
    (hb : R.Pred2 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.eq6 ^ r) • Y))) ≤ 4 * R.n * √W.mulDefEqFieldSub := by
  have small : R.Pred2 ((𝔭.eq6 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine pred_smul hb _ ?_
    filter_upwards [pow_mul_exp_le_exp hl r le_rfl, NSPred7.zero_lt7] with i h tendstoAtTop
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (zero_le51 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) tendstoAtTop.le
  have hZ' : R.Pred45 (Z + (𝔭.eq6 ^ r) • Y) (z 0) :=
    (pred_eq_gt_add_eq_gt_and eqGt5 (fun _ => hY) (eqFilter_unit_eq_gt (eqGt5.1 ()) hY hi) (fun i y => (𝔭.eq6 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.eq_smul_one eqGt5, W.eq_smul_one hZ', Nat.cast_zero, MetricSpaceZeroMulAction.zero_smul', MetricSpaceZeroMulAction.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [eqGt5.1 (), hY]
  obtain ⟨T, hT, hind⟩ := aux55 l (hl.1 r le_rfl).2
  have hTi := eqFilter (R := R) (hT.1 ()) l hind
  obtain ⟨hT', x2⟩ := pred_eq_gt_add_eq_gt_and hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocAndFilterLe ![Z, T + Y] ![z 0, z r] :=
    locAnd3 eqGt5 hT' (x2.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocAndFilterLe ![Z + (𝔭.eq6 ^ r) • Y, T] ![z 0, z r] :=
    locAnd3 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.eq6 ^ r) i * x 1)
  have d₁ := W.dist_add_pow_smul_le_mul_sqrt i1 hc hr hl c₁
  have d₂ := W.dist_add_pow_smul_le_mul_sqrt i1 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.eq6 ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.eq6 ^ r) • Y + (𝔭.eq6 ^ r) • T)))]
end ConeActMulAction

end CoreLib.NSAbsFinEq

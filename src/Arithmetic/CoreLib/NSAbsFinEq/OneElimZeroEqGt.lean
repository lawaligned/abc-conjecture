module

public import Arithmetic.CoreLib.NSAbsFinEq.DistLe
public import Arithmetic.CoreLib.NSAbsFinEq.Lemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux7
open UltrafilterFilterLeAtTopImp ConeActMulAction NSPred9 L2

variable {R : UltrafilterFilterLeAtTopImp} {W : ConeActMulAction R} {w : ℕ → Fin R.n → ℝ≥0}

theorem pred_zero_add_one_pow_add_one (hw : ∀ i, field33 (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : fn3}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    Pred64 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.eq6 ^ (k + 1)) ∧ Pred64 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.eq6 ^ (k + 1)) := by
  have step : ∀ k < r, Pred64 W 𝔭 s a (e k) (e (k + 1)) 𝔭.eq6 ∧ Pred64 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.eq6) := by
    intro k hk
    refine pred_and_pred_sub hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.pred_mul2 h₁ h₂ h₃ p' q q', p'.pred_mul2 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def zeroOne {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def eq4 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def oneElimZeroEqGt {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def oneElimEqGtZeroOne {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => zeroOne w r (α, p.2)) 0

private def aux12 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem mem7 {𝔭 : fn3} {𝔖 r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, aux12 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem pred_aux_oneElim_add_oneElim_inl_zero (hw : ∀ i, field33 (w (i + 1)) (w i)) {𝔭 : fn3} {𝔖 r z} (hr : 0 < r)
    (hl : W.LeMemAnd 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    Pred64 W 𝔭 (aux12 z r m) (oneElimEqGtZeroOne w r m + oneElimZeroEqGt w r l) (.inl 0) (.inl 1) (𝔭.eq6 ^ r) := by
  have h := pred_zero_add_one_pow_add_one hw (a := oneElimEqGtZeroOne w r m + oneElimZeroEqGt w r l) hl (mem7 hl m) (eq4 r l) ?_ ?_ ?_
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
    inner_ (W.K Z (oneElimZeroEqGt w r l)) (W.K Z (oneElimZeroEqGt w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.inner__eq_sum_fin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ h6 => by simp [oneElimZeroEqGt, h6]) (by simp)]
  split_ifs with hl <;> simp [oneElimZeroEqGt, hl]

private theorem oneElim_eq_comp_inl_zeroOne {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → impOmegaImp} (h : fn2 R Z) :
    W.K Z (oneElimEqGtZeroOne w r m) = W.K (Z ∘ .inl) (zeroOne w r) :=
  W.field122 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [oneElimEqGtZeroOne])

theorem locAnd_add_pow_smul_zero_and_zeroOne (hw : ∀ i, field33 (w (i + 1)) (w i)) {𝔭 : fn3} (i1 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.LeMemAnd 𝔭 𝔖 r z) {Z Y : impOmegaImp} (h : R.LocAndFilterLe ![Z, Y] ![z 0, z r]) :
    R.LocAndFilterLe ![Z + (𝔭.eq6 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (zeroOne w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.eq6 ^ r) • Y, Y] (zeroOne w r)) := by
  have aux10 : ∀ m : ℕ, ∃ V : Fin m × Fin r → impOmegaImp, R.LocAndFilterLe (Sum.elim ![Z, Y] V) (aux12 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := locAnd_elim_eq_gt h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have hyperfilterDefTheoremImp : ∀ {m : ℕ} (V : Fin m × Fin r → impOmegaImp),
      eq_gt (.inl 0) (.inl 1) (𝔭.eq6 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.eq6 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := aux10 1
    exact hyperfilterDefTheoremImp V ▸ (pred_aux_oneElim_add_oneElim_inl_zero hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.dist_le5 i1 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := aux10 (m + 1)
  have hV' := (pred_aux_oneElim_add_oneElim_inl_zero hw hr hl 0 _ hV).1
  have hF := fn2.aux433 hV
  have hF' := fn2.aux433 hV'
  refine ⟨_, inferInstance, _, _, oneElimEqGtZeroOne w r (m + 1), oneElimEqGtZeroOne w r (m + 1), fun l => oneElimZeroEqGt w r l.succ,
    fun l => oneElimZeroEqGt w r l.succ, hF, hF', hc _ _ hV (mem7 hl _), hc _ _ hV' (mem7 hl _),
    oneElim_eq_comp_inl_zeroOne hF, by rw [oneElim_eq_comp_inl_zeroOne hF', hyperfilterDefTheoremImp], fun l => W.eq129 hF hF' _ ?_, fun l => ?_, fun l l' h6 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [eq_gt]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricSpaceZeroMulAction.nrm_pow_eq, inner__oneElim_eq_sum_fin_sum_fin hF, ite_eq_left rfl]
  · exact (inner__oneElim_eq_sum_fin_sum_fin hF _ _).trans (ite_eq_right fun e => h6 (Fin.succ_injective _ e))
  · rw [(pred_aux_oneElim_add_oneElim_inl_zero hw hr hl l.succ _ hV).2, dist_self]

theorem eqFilter_unit_eq_gt {Z Y : impOmegaImp} (eqGt5 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, Y i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (Y i)))) :
    R.EqFilterEqGt Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => zero_le_iSup3 _ _) fun i => ?_
  have := iSup_map_le_iSup (eqGt12.map fun ω => (Z i ω, Y i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable2 (eqGt5 i)).prodMk (measurable2 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable2 (hY i))] at this

theorem locAnd3 {X Y : impOmegaImp} {x y} (hX : R.Pred45 X x) (hY : R.Pred45 Y y)
    (h : R.EqFilterEqGt Y fun _ : Unit => X) : R.LocAndFilterLe ![X, Y] ![x, y] := by
  have := (LocAndFilterLe.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end CoreLib.NSAbsFinEq.NSAux7

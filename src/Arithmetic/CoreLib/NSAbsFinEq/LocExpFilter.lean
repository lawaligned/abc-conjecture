module

public import Arithmetic.CoreLib.NSAbsFinEq.DistLe
public import Arithmetic.CoreLib.NSAbsFinEq.LocAnd

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSLocExpFilter
open UltrafilterFilterLeAtTopImp ConeActMulAction

variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem only_eq2 [DecidableEq σ] {Z : σ → impOmegaImp} (h : fn2 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.eq_gt_one_eq h α (top R.n t)

theorem mem_range2 {Z : σ → impOmegaImp} (h : fn2 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, only_eq2 W h t α⟩

theorem inner__eq_zero5 {Z : σ → impOmegaImp} (h : fn2 R Z) {α γ : σ} (h8 : α ≠ γ) (s t : ℝ≥0) :
    inner_ (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← only_eq2 W h, ← only_eq2 W h, W.inner__eq_sum_fin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, h8]
  · simp [only, hδ]

theorem eq_gt_top_eq {X Y : impOmegaImp} (h : fn2 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.eq_unit_eq_gt h _

theorem update_zero_smul_zero (X V : impOmegaImp) (β : impTheoremOmega) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : impTheoremOmega) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem add_smul2 {X V : impOmegaImp} (h : fn2 R ![X, V]) {β : impTheoremOmega} (hβ : R.Exists2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.Pred45 (V + β • X) z) : fn2 R ![V + β • X, V] := by
  rw [← update_zero_smul_zero]
  exact h.eq_gt zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem add_smul_eq {X V : impOmegaImp} (h : fn2 R ![X, V]) {β : impTheoremOmega} (hβ : R.Exists2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.Pred45 (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← eq_gt_top_eq W h, ← eq_gt_top_eq W (add_smul2 h hβ h0 hs), ← update_zero_smul_zero]
  exact W.field153 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (exists_eq_gt 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem smul_eq_mul12 {𝔭 : fn3} (h6 : 𝔭.IsValid R) (t : ℝ≥0) (z x : W.X) : W.fn188 𝔭 (t • z) x = t * W.fn188 𝔭 z x := by
  rw [fn188, fn188, W.smulEq _ _ _ _ h6, MetricSpaceZeroMulAction.inner__smul_eq_mul2, mul_sub]

theorem dist_pow_le_mul_nrm_add_mul {𝔭 : fn3} (h6 : 𝔭.IsValid R) {x' x'' ω : W.X} (h : inner_ x' ω ≤ inner_ x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * nrm ω + 4 * δ ^ 2 + 8 * W.fn188 𝔭 ω x' := by
  refine (W.dist_pow_le_mul_dist_mul_nrm h6 x' x'' ω h).trans ?_
  gcongr

structure LocExpFilter (R : UltrafilterFilterLeAtTopImp) (𝔭 : fn3) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : impOmegaImp) (f3 fn270 : ℕ → ℝ) (β : impTheoremOmega) : Prop where
  field79 : R.Pred45 X f3
  pred3 : R.Pred45 L fn270
  loc4 : ∀ i, Loc (Y i)
  exp : R.Exists2 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.EqFilterEqGtRealAbs L (β • X + (𝔭.eq6 ^ r) • Y)
  below : R.Pred2 Y fun i => Real.exp (z r i) / R.J i
  le24 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (f3 i) ≤ Real.exp (z 0 i)

variable {𝔭 : fn3} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : impOmegaImp} {f3 fn270 : ℕ → ℝ} {β : impTheoremOmega}

theorem LocExpFilter.loc2 (d : LocExpFilter R 𝔭 r z X L Y f3 fn270 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.field79.1 () i, d.pred3.1 () i, d.loc4 i]

theorem LocExpFilter.pred_add_smul_zero (d : LocExpFilter R 𝔭 r z X L Y f3 fn270 β) (hV : R.Pred45 V (z 0))
    (hi : R.EqFilterEqGt V ![X, L, Y]) : R.Pred45 (V + β • X) (z 0) ∧ R.EqFilterEqGt (V + β • X) ![X, L, Y] := by
  refine pred_add_smul_and hV d.loc2 hi β 0 (pred_smul d.field79.fn45 ?_)
  filter_upwards [d.le24, NSPred7.zero_lt7] with i hi tendstoAtTop
  rw [le_div_iff₀ tendstoAtTop]
  push_cast at hi
  linarith

theorem LocExpFilter.eqFilter_add_smul_add (d : LocExpFilter R 𝔭 r z X L Y f3 fn270 β) (V : impOmegaImp) :
    R.EqFilterEqGtRealAbs (V + L) (V + β • X + (𝔭.eq6 ^ r) • Y) := by
  rw [add_assoc]
  exact eqFilter_add V d.form

theorem LocExpFilter.add_add4 (d : LocExpFilter R 𝔭 r z X L Y f3 fn270 β) (hl : W.LeMemAnd 𝔭 𝔖 r z) (hV : R.Pred45 V (z 0))
    (hi : R.EqFilterEqGt V ![X, L, Y]) : R.Pred45 (V + β • X + (𝔭.eq6 ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.pred_add_smul_zero hV hi
  refine (pred_add_smul_and hW d.loc2 hi' _ 2 (pred_smul d.below ?_)).1
  filter_upwards [pow_mul_exp_le_exp (zero_le51 𝔭) fun α hα => (hl.2 α hα).2, NSPred7.zero_lt7] with i hi tendstoAtTop
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi tendstoAtTop.le

theorem LocExpFilter.aux29 (d : LocExpFilter R 𝔭 r z X L Y f3 fn270 β) (h6 : 𝔭.IsValid R) (hc : W.FintypeImpMem 𝔭 𝔖)
    (hl : W.LeMemAnd 𝔭 𝔖 r z) (hV : R.Pred45 V (z 0)) (hi : R.EqFilterEqGt V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.mulDefEqFieldSub + 8 * r * W.fn188 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.pred_add_smul_zero hV hi
  have hsum := d.add_add4 W hl hV hi
  have h8 : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).paired (d.pred3.1 () i)).comp fun c => c.1 + c.2
  have p3 : R.Pred45 (V + (1 : impTheoremOmega) • L) (z 0) := by
    rw [one_smul]
    exact pred72 hsum h8 (d.eqFilter_add_smul_add V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : impTheoremOmega) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have f4 : fn2 R ![X, V] := .aux433 (locAnd5 (locAnd6 hV d.loc2 hi 0 d.field79))
  have fL : fn2 R ![L, V] := .aux433 (locAnd5 (locAnd6 hV d.loc2 hi 1 d.pred3))
  have h5 := W.dist_add_pow_smul h6 hc hl hW d.loc4 (eqFilter_eq_gt_eq_gt (hW.1 ()) d.loc2 hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.eq6 ^ r) • Y) = W.ζ r (V + (1 : impTheoremOmega) • L) := by
    rw [one_smul]
    exact W.field139 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h8) fun _ => (d.eqFilter_add_smul_add V).symm
  rw [e] at h5
  have p₁ : inner_ (W.ζ r (V + β • X)) (W.ζ r V) = 0 := inner__eq_zero5 W (add_smul2 f4 d.exp d.ne hW) zero_ne_one r r
  have p₂ : inner_ (W.ζ r (V + (1 : impTheoremOmega) • L)) (W.ζ r V) = 0 :=
    inner__eq_zero5 W (add_smul2 fL (exists_eq_gt 1) h1 p3) zero_ne_one r r
  have h4 := dist_pow_le_mul_nrm_add_mul W h6 (p₁.trans p₂.symm).le h5
  rw [add_smul_eq W f4 d.exp d.ne hW, add_smul_eq W fL (β := 1) (exists_eq_gt 1) h1 p3, W.nrm_eq_mul_sqrt hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.mulDefEqFieldSub ^ 2 = W.mulDefEqFieldSub := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.zeroLt7.le)
  rw [W.eq_smul_one hV r, smul_eq_mul12 W h6, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem one_add_smul_eq (h6 : 𝔭.IsValid R) {V' : impOmegaImp} {v} (h : R.LocAndFilterLe ![V, X] ![v, f3]) (h' : R.LocAndFilterLe ![V', X] ![v, f3])
    (hs : R.Pred45 (V + β • X) v) (t : ℝ≥0) :
    W.fn188 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.fn188 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.inv2 h.1 h'.1 (h.eqGt34 h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.pred16 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.smul_eq12 h6]

theorem dist_le3 (h6 : 𝔭.IsValid R) (hc : W.FintypeImpMem 𝔭 𝔖) (hX : R.Pred45 X f3) (hL : R.Pred45 L fn270)
    (hX' : f3 ∈ 𝔖) (hL' : fn270 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (fn94 : R.FilterLeAnd v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.Pred45 V v → R.EqFilterEqGt V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_le5 h6 _ _ e (t * √W.mulDefEqFieldSub) fun m => ?_
  obtain ⟨V, hV, hi, x2⟩ := locAnd_elim_eq_gt l (w := fun _ : Fin m => v) fun _ => fn94
  have h8 : R.LocAndFilterLe (Sum.elim (fun _ : Unit => X) V) _ := x2 (fun _ _ x => x 0) _ hX
  have h9 : R.LocAndFilterLe (Sum.elim (fun _ : Unit => L) V) _ := x2 (fun _ _ x => x 1) _ hL
  have f4 := fn2.aux433 h8
  have fL := fn2.aux433 h9
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), f4, fL,
    hc _ _ h8 (by rintro (_ | _) <;> assumption), hc _ _ h9 (by rintro (_ | _) <;> assumption),
    only_eq2 W f4 t _, only_eq2 W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [only_eq2 W f4, only_eq2 W fL]
    rfl
  · rw [only_eq2 W f4]
    exact (W.nrm_eq_mul_sqrt (hV.pred16 k) t).le
  · simp only [only_eq2 W f4]
    exact inner__eq_zero5 W f4 (Sum.inr_injective.ne hk) t t
  · rw [W.add_eq7 f4, W.add_eq7 fL, only_eq2 W f4, only_eq2 W f4, only_eq2 W fL, only_eq2 W fL]
    exact h (V k) (hV.pred16 k) (eqFilter (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end CoreLib.NSAbsFinEq.NSLocExpFilter

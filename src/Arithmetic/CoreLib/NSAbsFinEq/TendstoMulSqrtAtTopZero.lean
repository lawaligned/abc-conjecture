module

public import Arithmetic.CoreLib.NSAbsFinEq.DistLe
import Arithmetic.CoreLib.NSAbsFinEq.LocExpFilter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

open UltrafilterFilterLeAtTopImp NSLocExpFilter

private theorem zero_le_mulAdd (n r : ℕ) : 0 ≤ mulAddMul2 n r := Real.sqrt_nonneg _

private theorem mulAdd_mul_pow_eq (n : ℕ) {r : ℕ} (hr : 0 < r) : (mulAddMul2 n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, mulAddMul2, Real.sq_sqrt (by positivity)]
  field_simp

private theorem mulAdd_le_mulSqrt (n r : ℕ) : mulAddMul2 n r ≤ mulSqrtMul n r := by
  have h0 := zero_le_mulAdd n r
  have h : mulAddMul2 n r ≤ √(8 * mulAddMul2 n r + 4 * mulAddMul2 n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [mulSqrtMul]
  linarith

namespace ConeActMulAction
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R)

private theorem zero_le_mulDef : 0 ≤ W.mulDefEqFieldSub := mul_nonneg R.n.cast_nonneg W.zeroLt7.le

theorem dist_pow_le_mul_add_mul_pow {𝔭 : fn3} (i1 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) {X L Y V : impOmegaImp}
    {x2 fn270} (hX : R.Pred45 X x2) (hL : R.Pred45 L fn270) (hX' : x2 ∈ 𝔖) (hL' : fn270 ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : impTheoremOmega} (hβ : R.Exists2 β) (h8 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h9 : R.EqFilterEqGtRealAbs L (β • X + (𝔭.eq6 ^ r) • Y)) (hb : R.Pred2 Y fun i => Real.exp (z r i) / R.J i)
    (h6 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (x2 i) ≤ Real.exp (z 0 i))
    (hV : R.Pred45 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) eqGt12) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.mulDefEqFieldSub + 8 * r * W.fn188 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : LocExpFilter R 𝔭 r z X L Y x2 fn270 β := ⟨hX, hL, hY, hβ, h8, h9, hb, h6⟩
  have hi' : R.EqFilterEqGt V ![X, L, Y] := eqFilter (hV.1 ()) d.loc2 fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.mulDefEqFieldSub + 8 * r * W.fn188 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.zero_le_mulDef
    have := W.zero_le62 i1 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (dist_le3 W i1 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← one_add_smul_eq W i1 (X := X) (locAnd6 hV d.loc2 hi' 0 hX) (locAnd6 hV' d.loc2 hi'' 0 hX)
    (d.pred_add_smul_zero hV hi').1]
  exact d.aux29 W i1 hc hl hV' hi''

def TowerConstants2 (R : UltrafilterFilterLeAtTopImp) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstants2.mem61 {𝔖} {z : ℕ → ℝ} (h : TowerConstants2 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem leMem_fin_eq_gt {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) (hg : W.And3 𝔖 P)
    {z} (hz : TowerConstants2 R 𝔖 z) (hs : R.FilterLeAnd z) (r : ℕ) :
    W.LeMemAnd (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * eq4 R i := by
  refine ⟨fun α _ => ⟨hz _, filterLe_eq_gt_add_mul hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * eq4 R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * eq4 R i) := by
    filter_upwards [tendsto_filter_atTop.eventually_ge_atTop 1] with i tendstoAtTop
    rw [← exp_eq_mul_pow tendstoAtTop, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_filter_atTop.eventually_ge_atTop 1] with i hi hPi tendstoAtTop
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.aux384 hPi tendstoAtTop).2.2.2
  calc R.J i * ((fn3.fin P).eq6 i : ℝ) = R.J i * P i := by simp [fn3.eq6]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ tendstoAtTop two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem mul_exp_le_exp (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * eq4 R i) := by
  filter_upwards [tendsto_filter_atTop.eventually_ge_atTop 1] with i tendstoAtTop
  rw [Real.exp_add, Real.exp_nat_mul, exp_eq_mul_pow tendstoAtTop, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_mul_pow_mul tendstoAtTop) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ tendstoAtTop two_ne_zero, one_le16 tendstoAtTop]

theorem dist_fin_le_mulAdd {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) (hg : W.And3 𝔖 P) {z}
    (hz : TowerConstants2 R 𝔖 z) {X X₂ : impOmegaImp} (h : R.Pred45 X z) (h₂ : R.Pred45 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.Struct (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ mulAddMul2 R.n r * r * √W.mulDefEqFieldSub := by
  have hl := W.leMem_fin_eq_gt hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have field67 := loc15 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, fn147 Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, field67 i]
  obtain ⟨V, hV, hi⟩ := aux55 l (hl.1 0 r.zero_le).2
  have h6 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * eq4 R i) := by
    filter_upwards [mul_exp_le_exp (R := R) z (k := r + 1 - 0) (by omega), NSPred7.zero_lt7] with i hi tendstoAtTop
    linarith [mul_pos tendstoAtTop (Real.exp_pos (z i))]
  have d : LocExpFilter R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * eq4 R i) X X₂ (fn147 Q X X₂) z z 1 := by
    refine ⟨h, h₂, field67, exists_eq_gt 1, Eventually.of_forall fun _ => one_ne_zero, ?_, pred36 Q h h₂ ?_, ?_⟩
    · have e : (fn3.fin P).eq6 ^ r = fn274 Q := funext fun i => by simp [fn3.eq6, Q]
      rw [one_smul, e]
      exact eqFilter_add_smul hc
    · filter_upwards [mul_exp_le_exp (R := R) z (k := r + 1 - r) (by omega), NSPred7.zero_lt7] with i hi tendstoAtTop
      rw [le_div_iff₀ tendstoAtTop]
      linarith
    · simpa using h6
  have h8 := W.dist_pow_le_mul_add_mul_pow (fin_isValid2 hP) hg.1 hl h h₂ hz.mem61 hz.mem61 field67 d.exp d.ne d.form d.below d.le24 hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.EqFilterEqGt V ![X, X₂, fn147 Q X X₂] := eqFilter (hV.1 ()) l hi
  have l2 : R.LocAndFilterLe ![V, X] _ := locAnd6 hV l hi' 0 h
  have eq37 : fn2 R ![V + (1 : impTheoremOmega) • X, V] :=
    add_smul2 (.aux433 (locAnd5 l2)) d.exp d.ne (d.pred_add_smul_zero hV hi').1
  rw [one_smul] at eq37 h8
  have clean : W.MemEqZeroDefFintypeImp (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ l2 (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.mem61⟩) h6
  have hcd : W.fn188 (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (mem_range2 W eq37 r 0) _ (mem_range2 W eq37 1 1)
  rw [hcd, mul_zero, add_zero, ← mulAdd_mul_pow_eq R.n hr, ← Real.sq_sqrt W.zero_le_mulDef, ← mul_pow] at h8
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (zero_le_mulAdd _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 h8

private theorem dist_fin_le_sqrt {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) (hg : W.And3 𝔖 P) {x y}
    (hx : TowerConstants2 R 𝔖 x) (hy : TowerConstants2 R 𝔖 y) {X X' Y : impOmegaImp} (h : R.LocAndFilterLe ![X, Y] ![x, y])
    (h' : R.LocAndFilterLe ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.Struct (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * mulAddMul2 R.n r + 4 * mulAddMul2 R.n r ^ 2) * r * √W.mulDefEqFieldSub := by
  have eq37 := fn2.aux433 h
  have p : inner_ (W.ζ r X) (W.ζ r Y) = 0 := inner__eq_zero5 W eq37 zero_ne_one r r
  have p' : inner_ (W.ζ r X') (W.ζ r Y) = 0 := inner__eq_zero5 W (.aux433 h') zero_ne_one r r
  have hcd : W.fn188 (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.mem61, hy.mem61⟩) _ (mem_range2 W eq37 r 0) _ (mem_range2 W eq37 r 1)
  have h4 := dist_pow_le_mul_nrm_add_mul W (fin_isValid2 hP) (p.trans p'.symm).le (W.dist_fin_le_mulAdd hP hg hx (h.pred16 0) (h'.pred16 0) hr hc)
  rw [hcd, show nrm (W.ζ r Y) = _ from W.nrm_eq_mul_sqrt (h.pred16 1) r, NNReal.coe_natCast] at h4
  have h0 := zero_le_mulAdd R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem dist_fin_le_mulSqrt {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) (hg : W.And3 𝔖 P) {x y}
    (hx : TowerConstants2 R 𝔖 x) (hy : TowerConstants2 R 𝔖 y) {X Y X₂ Y₂ : impOmegaImp} (h : R.LocAndFilterLe ![X, Y] ![x, y])
    (h₂ : R.LocAndFilterLe ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.Struct (fun i => P i ^ r) X X₂)
    (hY : R.Struct (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ mulSqrtMul R.n r * r * √W.mulDefEqFieldSub := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := locAnd_and_locAnd_and h h₂ _ (one_le_pow_and hP (h.2.1 0) r) hX
  have s₁ := W.dist_fin_le_sqrt hP hg hx hy h c₁ hr e₁
  have s₂ := W.dist_fin_le_sqrt hP hg hy hx (locAnd5 c₁) (locAnd5 c₂) hr hY
  have s₃ := W.dist_fin_le_sqrt hP hg hx hy c₂ h₂ hr e₂
  rw [MetricSpaceZeroMulAction.eq70 (W.ζ r Y), MetricSpaceZeroMulAction.eq70 (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [mulSqrtMul]
  ring

theorem dist_fin_ge_zero {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) (hg : W.And3 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstants2 R 𝔖 (z α) ∧ 0 < R.fn65 (z α))
    {Z Z₂ : σ → impOmegaImp} (h : R.LocAndFilterLe Z z) (h₂ : R.LocAndFilterLe Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.Struct (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ mulSqrtMul R.n r * r * √W.mulDefEqFieldSub := by
  have scale : ∀ {Z : σ → impOmegaImp}, fn2 R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun eqGt5 => by
    rw [← W.smul_eq_smul10 eqGt5]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have eq37 := fn2.aux433 h
  have h8 := fn2.aux433 h₂
  rw [scale eq37, scale h8]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((zero_le_mulAdd _ _).trans (mulAdd_le_mulSqrt _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.comp_eq_gt_one eq37 e, ← W.comp_eq_gt_one h8 e]
    refine (W.dist_fin_le_mulAdd hP hg (hz (e ())).1 (h.pred16 _) (h₂.pred16 _) hr (hc _)).trans ?_
    gcongr
    exact mulAdd_le_mulSqrt _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.LocAndFilterLe (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.LocAndFilterLe (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.comp_eq_gt_one eq37 e, ← W.comp_eq_gt_one h8 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, eq_gt_top_eq W (.aux433 c), eq_gt_top_eq W (.aux433 c₂)]
    exact W.dist_fin_le_mulSqrt hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end ConeActMulAction
theorem tendsto_mulSqrt_atTop_zero (n : ℕ) : Tendsto (mulSqrtMul n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (mulAddMul2 n) atTop (𝓝 0) := by
    unfold mulAddMul2
    simpa using inner.sqrt
  unfold mulSqrtMul
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end CoreLib.NSAbsFinEq

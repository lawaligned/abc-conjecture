module

public import Arithmetic.CoreLib.NSAbsFinEq.InnerEqSumFin
public import Arithmetic.CoreLib.NSAbsFinEq.DistPowLeMulDistMulNrm

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

theorem UltrafilterFilterLeAtTopImp.LocAndFilterLe.pred_add_smul {R : UltrafilterFilterLeAtTopImp} {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) {α γ : σ}
    (h6 : α ≠ γ) {u : impTheoremOmega}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.Pred45 (Z α + u • Z γ) (z α) := by
  refine (UltrafilterFilterLeAtTopImp.pred_eq_gt_add_eq_gt_and (h.pred16 α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.eqFilter_comp α _ fun _ => h6.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine UltrafilterFilterLeAtTopImp.EqFilterEq.mono' (h.pred16 γ).fn45 (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.eventually_gt_atTop 0] with i hi tendstoAtTop
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' tendstoAtTop, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace ConeActMulAction
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R) {𝔭 : fn3} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → impOmegaImp}

def FieldAddField (𝔭 : fn3) (x z : W.X) : Prop := ∀ p, W.field5 𝔭 x p + W.field5 𝔭 z p ≤ W.field5 𝔭 (x ⊞ z) p

theorem le_mul_nrm_pow (h8 : 𝔭.IsValid R) {x z : W.X} {ς : ℝ≥0} (h9 : 0 < ς) (h : W.FieldAddField 𝔭 x (ς • z)) :
    W.fn188 𝔭 z x ≤ ς * (nrm z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.field_smul_eq_mul_nrm_pow h8 1 x
  have subLe := W.sub12 h8 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := MetricSpaceZeroMulAction.inner_BoxEq x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.eqZero _ _ h8, W.distEq _ _ h8] at subLe
  rw [← MetricSpaceZeroMulAction.nrm_pow_eq, ← MetricSpaceZeroMulAction.nrm_pow_eq, ← MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_smul_eq_mul_nrm, MetricSpaceZeroMulAction.inner__smul_eq_mul2] at norm
  rw [W.smulEq _ _ _ _ h8, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h9)
  rw [fn188]
  nlinarith [sq_nonneg (nrm (x ⊞ ς • z) - nrm x)]

theorem fieldAdd (h8 : 𝔭.IsValid R) (eqGt5 : fn2 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.FieldAddField 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.FieldAddField 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have field5 : Continuous fun x => W.field5 𝔭 x p := (W.continuous_field h8).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuous9 eqGt5).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuous9 eqGt5).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((field5.comp fst).add (field5.comp snd)) (field5.comp (MetricSpaceZeroMulAction.continuous_eq_gt_one.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem memEq_range (h8 : 𝔭.IsValid R) (eqGt5 : fn2 R Z) (h : ∀ a b, W.FieldAddField 𝔭 (W.K Z a) (W.K Z b)) :
    W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.zero_le62 h8 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (nrm (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς h9 => W.le_mul_nrm_pow h8 h9 ?_)
  rw [← W.smul_eq_smul10 eqGt5]
  exact h _ _

theorem memEq_range2 (h8 : 𝔭.IsValid R) {g : ProjectiveVarieties} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z))) : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.smul_eq12 h8]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem memEq_range_comp (eqGt5 : fn2 R Z) (e : τ ≃ σ) (h : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z))) :
    W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.comp_eq_gt_one eqGt5 e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem memEq_range3 (h8 : 𝔭.IsValid R) {z} (eqGt5 : R.LocAndFilterLe Z z) (hZ' : R.LocAndFilterLe Z' z)
    (h : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z))) : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.inv2 eqGt5.1 hZ'.1 (eqGt5.eqGt34 hZ')
  exact W.memEq_range2 h8 (hg (fun α _ v => v α) fun α => ⟨_, eqGt5.pred16 α⟩) h

theorem zero_add_one_zero {Z : Fin 2 → impOmegaImp} {z} (eqGt5 : R.LocAndFilterLe Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : fn2 R ![Z 0 + Z 1, Z 0] := by
  have size : R.Pred45 (Z 0 + (1 : impTheoremOmega) • Z 1) (z 0) := eqGt5.pred_add_smul zero_ne_one (by simpa using hz)
  have eq_gt := (fn2.aux433 eqGt5).eq_gt (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert eq_gt.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem memEq_range_zero_add (h8 : 𝔭.IsValid R) {Z Z' : Fin 2 → impOmegaImp} {z} (eqGt5 : R.LocAndFilterLe Z z) (hZ' : R.LocAndFilterLe Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.inv2 eqGt5.1 hZ'.1 (eqGt5.eqGt34 hZ')
  have form : ∀ Y : Fin 2 → impOmegaImp, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (zero_add_one_zero eqGt5 hz).1)
  rw [form, form] at move
  exact W.memEq_range2 h8 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : impTheoremOmega}

def EqGtEq (𝔭 : fn3) (u : impTheoremOmega) (Z : σ → impOmegaImp) (α γ : σ) : Prop :=
  ∀ a, field33 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem fn2.update_add_smul (eqGt5 : fn2 R Z) (h6 : α ≠ γ) (hs : ∃ y, R.Pred45 (Z α + u • Z γ) y) :
    fn2 R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using eqGt5.eq_gt h6 (β := 1) (χ := u) (UltrafilterFilterLeAtTopImp.exists_eq_gt 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem nrm_eq_nrm12 (eqGt5 : fn2 R Z) (hZ' : fn2 R Z') (a) : nrm (W.K Z' a) = nrm (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulAction.nrm_pow_eq, MetricSpaceZeroMulAction.nrm_pow_eq, W.inner__eq_sum_fin eqGt5, W.inner__eq_sum_fin hZ']

theorem eqGt28 (h8 : 𝔭.IsValid R) (eqGt5 : fn2 R Z) (h6 : α ≠ γ) (hs : ∃ y, R.Pred45 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | field33 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.EqGtEq 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.distLeDist 𝔭 x y h8).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.continuous9 (eqGt5.update_add_smul h6 hs))) (ν.comp (W.continuous9 eqGt5))) (hT ha)

theorem eqGt_comp (eqGt5 : fn2 R Z) (e : τ ≃ σ) {α γ : τ} (h6 : α ≠ γ)
    (hs : ∃ y, R.Pred45 (Z (e α) + u • Z (e γ)) y) (h : W.EqGtEq 𝔭 u Z (e α) (e γ)) :
    W.EqGtEq 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.comp_eq_gt_one eqGt5 e, ← W.comp_eq_gt_one (eqGt5.update_add_smul (e.injective.ne h6) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem eqGt27 (h8 : 𝔭.IsValid R) {z} (eqGt5 : R.LocAndFilterLe Z z) (hZ' : R.LocAndFilterLe Z' z) (h6 : α ≠ γ)
    (hs : ∃ y, R.Pred45 (Z α + u • Z γ) y) (h : W.EqGtEq 𝔭 u Z α γ) : W.EqGtEq 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.inv2 eqGt5.1 hZ'.1 (eqGt5.eqGt34 hZ')
  have form : ∀ Y : σ → impOmegaImp, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((fn2.aux433 eqGt5).update_add_smul h6 hs).1) a
  have statement_eq : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, eqGt5.pred16 δ⟩) a
  rw [form, form] at move
  rw [← move, ← statement_eq, W.smulEqSmul2 _ _ _ h8, W.smulEqSmul2 _ _ _ h8, h a ha]
end Step

theorem nrm_pow_sub_mul (h8 : 𝔭.IsValid R) {z₀ h10 x₀ xs c : W.X} {e : ℝ} (hn : nrm h10 = nrm z₀) (hx : nrm x₀ ≤ nrm z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs h10 ≤ e) (hc : dist z₀ c ≤ e) (h11 : nrm c ≤ nrm z₀)
    (h : nrm x₀ ^ 2 - dist c x₀ * nrm x₀ ≤ W.field5 𝔭 xs (W.ν 𝔭 c)) :
    nrm z₀ ^ 2 - 6 * e * nrm z₀ ≤ W.field5 𝔭 h10 (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ nrm z₀ := dist_nonneg
  have low : nrm z₀ - e ≤ nrm x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have imp2 : dist c x₀ * nrm x₀ ≤ 2 * e * nrm z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have h14 := W.field_sub_field_le h8 xs h10 (W.ν 𝔭 c)
  have point := W.sub12 h8 h10 (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.distEq _ _ h8] at h14
  rw [hn] at point
  have e₁ : dist xs h10 * nrm c ≤ e * nrm z₀ := mul_le_mul hs h11 dist_nonneg he
  have e₂ : nrm z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ nrm z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.distLeDist 𝔭 c z₀ h8).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (nrm x₀ - nrm z₀), mul_le_mul_of_nonneg_left low hz]

end ConeActMulAction
end CoreLib.NSAbsFinEq

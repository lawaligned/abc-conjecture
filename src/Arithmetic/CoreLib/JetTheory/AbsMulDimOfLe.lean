module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetAndCell

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSGroupRing
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : Struct47 dep)

def fn243 (τ : Jet.VarT dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (absZeroLeAndSum τ c N')
def abs3 (τ : Jet.VarT dep → ℝ) (c : ℝ) : ℝ := (abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def GroupRing (τ : Jet.VarT dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem mul_card_varT_dep : 100 * (Fintype.card (Jet.VarT dep) * S.P.ε) ≤ 1 := by linarith [S.ok.one12, S.ok.ε_pos]
theorem le_one15 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (Jet.VarT dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.one12, S.ok.ε_pos]
theorem zero_le45 (τ : Jet.VarT dep → ℝ) (c N' : ℝ) : 0 ≤ fn243 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem le223 (τ : Jet.VarT dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : fn243 S τ c N₁ ≤ fn243 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (real_absZero_le_real_absZero hc hN) S.ok.r_pos.le
theorem mul_real_absZero_varT2 : S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) ≤ 2 * S.X.relAlgDef S.P := by
  have pos : 0 ≤ S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) := zero_le45 S 0 0 _
  have imp2 := (abs_le.1 S.abs_relAlg_sub_mul).1
  nlinarith [mul_card_varT_dep S]
theorem le276 (τ : Jet.VarT dep → ℝ) (c : ℝ) : fn243 S τ c S.P.N ≤ 2 * S.X.relAlgDef S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volume_absZero_ne_top _ _ _)) S.ok.r_pos.le) (mul_real_absZero_varT2 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem aux483 (τ : Jet.VarT dep → ℝ) (c : ℝ) : |(fn61 (one11 dep) S.κ).real (S.P.interAbsEq (absZeroLeAndSum τ c S.P.N)) - fn243 S τ c S.P.N| ≤
    20 * Fintype.card (Jet.VarT dep) * S.P.ε * S.X.relAlgDef S.P := by
  have flat := S.ok.setImpMeasurableSet _ (measurableSet_absZero τ c S.P.N) fun x hx β =>
    ⟨(zero_le_and_le τ c _ x hx β).1, by linarith [(zero_le_and_le τ c _ x hx β).2, S.zero_lt20]⟩
  have pos : 0 ≤ 10 * Fintype.card (Jet.VarT dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (le276 S τ c) pos).trans_eq (by ring))

theorem add9 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Struct47 dep) (τ : Jet.VarT dep → ℝ) (c : ℝ), GroupRing τ →
    fn243 S τ (c + 4 * Fintype.card (Jet.VarT dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (Jet.VarT dep) * S.P.Δ) ≤
      fn243 S τ c S.P.N + C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C, hC, subLe⟩ := real_absZero_add_le (Jet.VarT dep)
  refine ⟨8 * Fintype.card (Jet.VarT dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.le235]
  have hε := S.ok.ε_pos
  have eqGt8 := (subLe S.P.N (4 * Fintype.card (Jet.VarT dep) * S.P.Δ) S.zero_lt20 (by positivity)
    (by linarith [card_varT_dep_mul S, S.zero_lt20])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (Jet.VarT dep) * S.P.Δ / S.P.N = 4 * Fintype.card (Jet.VarT dep) * S.P.ε := by
    rw [S.ok.eqMul, div_eq_iff S.zero_lt20.ne']
    ring
  rw [ratio] at eqGt8
  have rescaleByOneDiv := mul_le_mul_of_nonneg_left eqGt8 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (mul_real_absZero_varT2 S)
    (show 0 ≤ C * (4 * Fintype.card (Jet.VarT dep) * S.P.ε) by positivity)
  unfold fn243
  linarith

variable {S} {t : Jet.VarT dep → ℕ} {C₀ : ℝ}
theorem abs_prodVar_mul_dimOf (h : S.GeneralPosition t C₀) : |S.prodVarTDepPowOne * dimOf (S.fn237 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem le_abs_mul_dimOf (h : S.GeneralPosition t C₀) {τ : Jet.VarT dep → ℝ} (hτ : GroupRing τ) (c : ℝ) :
    fn243 S τ c S.P.N ≤ abs3 S τ c * dimOf (S.fn237 t) + 2 * |C₀| * S.P.ε * S.X.relAlgDef S.P := by
  have count := mul_le_mul_of_nonneg_right (prod_mul_real_absZero (w := fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_pow_one2 S _) (fun β => (hτ.1 β).1) c S.P.N) (ValLattice.zero_le28 (S.fn237 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (abs_prodVar_mul_dimOf h)).1
    (measureReal_nonneg (μ := volume) (s := absZeroLeAndSum τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (le276 S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold fn243 abs3 Struct47.prodVarTDepPowOne at *
  rw [eq_dimOf] at count
  linarith

theorem abs_mul_dimOf_le (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Struct47 dep) t, S.GeneralPosition t C₀ →
    ∀ (τ : Jet.VarT dep → ℝ) (c c' : ℝ), GroupRing τ → c + Fintype.card (Jet.VarT dep) ≤ c' + 4 * Fintype.card (Jet.VarT dep) * S.P.Δ →
      abs3 S τ c * dimOf (S.fn237 t) ≤ fn243 S τ c' S.P.N + C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C, hC, eqGt8⟩ := add9 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.zero_lt_relAlg
  have count := mul_le_mul_of_nonneg_right (abs_ncard_le_prod (w := fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_pow_one2 S _) hτ.1 c S.P.N) (ValLattice.zero_le28 (S.fn237 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (abs_prodVar_mul_dimOf h)).2 (measureReal_nonneg (μ := volume)
    (s := absZeroLeAndSum τ (c + Fintype.card (Jet.VarT dep)) (S.P.N + Fintype.card (Jet.VarT dep))))
  have wide : (Fintype.card (Jet.VarT dep) : ℝ) * 1 ≤ Fintype.card (Jet.VarT dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.le235]) (Nat.cast_nonneg _)
  have imp2 := (le223 S τ hc (N₁ := S.P.N + Fintype.card (Jet.VarT dep)) (by linarith)).trans (eqGt8 S τ c' hτ)
  have small : C * S.P.ε * S.X.relAlgDef S.P ≤ C * 1 * S.X.relAlgDef S.P := by gcongr; exact le_one15 S
  have bound : fn243 S τ (c + Fintype.card (Jet.VarT dep)) (S.P.N + Fintype.card (Jet.VarT dep)) ≤ (2 + C) * S.X.relAlgDef S.P := by
    linarith [le276 S τ c']
  have rescaleByOneDiv := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold fn243 abs3 Struct47.prodVarTDepPowOne at *
  rw [eq_dimOf] at count
  linarith

variable (S)
theorem mem_abs_varT_dep_eq_gt_pow (ω : ι → ℝ) (c : ℝ) (a : Jet.Mon dep) :
    a ∈ abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      Jet.weightEqGt S.p 1 a < S.P.N ∧ Jet.weightEqGt S.p ω a ≤ c := by
  have := zero_lt13 S
  simp only [weightEq_eq_sum_mul_weightEq, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem dimOf_defImp_eq_finrank_fpbar_mul_dimOf (t : Jet.VarT dep → ℕ) (b : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N)) :
    dimOf (S.defImp t b) = Module.finrank (Fpbar S.p) b * dimOf (S.fn237 t) := by
  rw [Struct47.defImp, dimOf_eq_mul_dimOf2, LinearEquiv.finrank_map_eq]

theorem defImp_le_defImp (t : Jet.VarT dep → ℕ) {b b' : Submodule (Fpbar S.p) (Jet.TruncDual S.p dep (Fpbar S.p) S.P.N)} (h : b ≤ b') :
    S.defImp t b ≤ S.defImp t b' := le_iff_mem_along.2 fun v fn94 => le_iff_mem_along.1 le_rfl v (Submodule.map_mono h fn94)

theorem annihDep_le_annihDep (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.annihDepFpbarVanishAtDep z T θ ≤ S.annihDepFpbarVanishAtDep z T θ' := by
  rw [Struct47.annihDepFpbarVanishAtDep, Struct47.annihDepFpbarVanishAtDep, ← S.h.dist.leImpFinset _ S.le233, ← S.h.dist.leImpFinset _ S.le233]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_fpbar_annihDep_eq (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (Fpbar S.p) (S.annihDepFpbarVanishAtDep z T θ) : ℝ) = abs3 S (fun β => fn126 (fn216 dep T) β) θ := by
  rw [Struct47.annihDepFpbarVanishAtDep, Jet.finrank_annih_dep_vanishAt, abs3]
  simp only [dep_eq_indWt_one]
  exact congrArg (fun s : Set (Jet.Mon dep) => (s.ncard : ℝ)) (Set.ext fun a => (mem_abs_varT_dep_eq_gt_pow S _ θ a).symm)

theorem card_one_dep_le (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (One3 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (Fpbar S.p) (S.annihDepFpbar ω γ) + abs3 S (fun β => ω β.1.1) γ := by
  have fin := abs_finite (w := fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) fun β => one_le_pow_one2 S _
  have total := mem_abs_varT_dep_eq_gt_pow S 0 0
  rw [S.card_one_dep_eq, Struct47.annihDepFpbar, Jet.finrank_annih_dep_wtLT, abs3, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (mem_abs_varT_dep_eq_gt_pow S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [weightEq_eq_sum_mul_weightEq]⟩

theorem groupRing_eq_gt_dep {T : Finset ι} (h : (fn216 dep T).Nonempty) : GroupRing fun β => (fn126 (fn216 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [fn126, hβ]⟩
  by_cases h : β ∈ fn216 dep T <;> simp [fn126, h]

end CoreLib.JetTheory.TransferProp.NSGroupRing

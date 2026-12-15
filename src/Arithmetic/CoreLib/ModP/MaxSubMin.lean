module

public import Arithmetic.CoreLib.ModP.OppositeRangeEq
public import Arithmetic.CoreLib.RFiltration.RepAndRepEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
open Set RFiltration.Flat

def maxSubMin (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_maxSub_iff_le {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ maxSubMin R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [maxSubMin, Int.le_floor, le_max_iff, le_min_iff]

theorem maxSub_mem_icc_sub (R : ℕ) (x : ℝ) : maxSubMin R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_maxSub_iff_le.2 (.inl (by simp)), ?_⟩
  rw [maxSubMin, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem maxSub_eq {R : ℕ} {x : ℝ} (h : |x| ≤ R) : maxSubMin R x = ⌊x⌋ := by
  rw [maxSubMin, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_eq_gt_maxSub (R : ℕ) : Measurable fun x => (maxSubMin R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : FinSystem.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : RFiltration.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem memLp_eq_gt_maxSub (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (maxSubMin R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurable_eq_gt_maxSub R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (maxSub_mem_icc_sub R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem rep_eq_gt_maxSub {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => maxSubMin R (f ω)) (fn54 R x) := by
  refine rep2 ((measurable_eq_gt_maxSub R).comp (Φ.field91 hx)) (memLp_eq_gt_maxSub (Φ.field91 hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (maxSubMin R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, le_maxSub_iff_le]
  rw [fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.indic_univ_top.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (indic_inv_ici_step hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.indic_empty_bot.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure Struct66 (Φ : RFiltration.Flat (M.Sub Unit) ν) (c : ProjLine.OppositePair M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.Indic {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.Indic {ω | t ≤ -μ ω} (c.z'.step t)

theorem OppositeRangeEq.eq45 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : ProjLine.OppositePair M} (h : OppositeRangeEq n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : Struct66 Φ c fun ω => maxSubMin R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => maxSubMin R (κ * f ω + θ)) c.z := h.z ▸ rep_eq_gt_maxSub (aux30 (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.field91 hz).neg (Φ.memLp hz).neg
  exact ⟨indic_inv_ici_step hz, h.eq391 (RFiltration.Flat.opposite2 hz hy) (RFiltration.Flat.pred5 hn hn' hy) ▸ indic_inv_ici_step hy⟩

variable {e c c' : ProjLine.OppositePair M} {μ φ ψ : Ω → ℤ}
theorem Struct66.fn256 (h : Struct66 Φ e μ) (m : ℤ) : Φ.Indic {ω | μ ω = m} (fn256 e m) :=
  ((h.z m).aux41 (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem Struct66.shift (h : Struct66 Φ c φ) (k : ℤ) : Struct66 Φ (auxSubAdd c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem AndStepEq.eq45 {cs : ℤ → ProjLine.OppositePair M} (h : AndStepEq e c cs) (he : Struct66 Φ e μ) (hμ : ∀ ω, μ ω ∈ iccSubTheorem e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, Struct66 Φ (cs m) (φ m)) : Struct66 Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, RFiltration.Pred37 e.z e.z' S →
      (∀ m, S ⊓ fn256 e m = T m ⊓ fn256 e m) → (∀ m, Φ.Indic (E m) (T m)) → Φ.Indic {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [eq_iccSub_sup_eq hS]
      simp only [eq]
      refine (Indic.sup2 _ fun m _ => (hE m).aux41 (he.fn256 m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.pred5.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.pred5.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem Struct66.spread_step_le_mul [Infinite K] {Λ : Struct34 K} (h : Struct66 Φ c φ) (h' : Struct66 Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : DefEqEq Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    ModularVal.spread ((ξ.fn275 j s c).step a) ((ξ.fn275 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.indic2 hB
  obtain ⟨T, hT⟩ := Φ.indic2 hB.compl
  have split : ∀ {E U}, Φ.Indic E U → Pred54 T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.eq105]
  refine ξ.spread_le_mul_dimOf j s c c' (hS.isCompl5 hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).aux41 hT).eq301 (((h'.z a).aux41 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).aux41 hT).eq301 (((h'.z' a).aux41 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end CoreLib.ModP

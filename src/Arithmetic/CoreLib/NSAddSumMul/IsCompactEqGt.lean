module

public import Arithmetic.CoreLib.Sample

@[expose] public section

open Filter Topology Set
noncomputable section
namespace CoreLib.NSAddSumMul

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def eqGt23 (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem isCompact_eqGt : IsCompact (eqGt23 ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem mem_eqGt (h : NonnegZeroLe2 v sh w) : w ∈ eqGt23 ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem eq_gt_sumMul (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => sumMulLog v w := by
  unfold sumMulLog
  fun_prop

theorem nonnegZero_eq_gt_sum {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, NonnegZeroLe2 v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    NonnegZeroLe2 v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k fn94 => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k fn94)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem add_sum_mul_sub {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (tendstoAtTop : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ NonnegZeroLe2 v sh w ∧
      d i ≤ sumMulLog v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ NonnegZeroLe2 v sh w ∧ d' ≤ sumMulLog v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := isCompact_eqGt.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => mem_eqGt hi.2.1)
  obtain ⟨impImp, share⟩ := nonnegZero_eq_gt_sum (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, impImp, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((tendstoAtTop β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((tendstoAtTop β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have fn224 := (((eq_gt_sumMul v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at fn224
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) fn224 (hu.mono fun i hi => hi.2.2)

end CoreLib.NSAddSumMul

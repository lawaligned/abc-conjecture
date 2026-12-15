module

public import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
public import Arithmetic.CoreLib.Closed.AppOneTheoremOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem ModularVal.sub_lt2 {L : Type*} [Lattice L] [ModularVal L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, fn94⟩ := ModularVal.isLUB3 dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => ModularVal.le79 (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := fn94.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace Closed2
variable {T : Closed2}

structure Pred (T : Closed2) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.Bounded2 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  powerOf : ∀ n ∈ P, ∀ ϑ, T.powerOf ϑ n ∈ P
  ne : P.Nonempty

theorem mem_unit6 : T.o ∈ T.L Unit := pow_unit_eq2 T.o ▸ T.mem_unit Unit
theorem mem_unit4 : T.o ∈ T.C Unit := T.fintypeLe Unit mem_unit6

theorem Bounded2.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded2 n φ) (le : φ ≤ φ') : T.Bounded2 n φ' :=
  ⟨(powerOf_le_powerOf2 le mem_unit4).trans h.1, h.2.trans (powerOf_le_powerOf2 (neg_le_neg le) mem_unit4)⟩

theorem rel_toReal_eq_sub {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toSubUnitFintype.fn269 S - T.toSubUnitFintype.fn269 S' := by
  rw [← eq_sub4 hS hS', fn248, T.rel2 h, ENNReal.toReal_zero, sub_zero]

theorem shift_eq2 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.powerOf (-s) x.pt.1 := by
  rw [T.fintypePowerOfOne, neg_neg]
  rfl

theorem SysAction.eq_app {Γ : Type} [Group Γ] (a : T.SysAction Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.le_iff_le3 g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.le_iff_le3 g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.le_iff_le3 g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace Pred
variable {P : Set (T.Sub Unit)} (h : T.Pred P)
include h

theorem mem_closure_mem {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.powerOf (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, x2⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, x3, hψ, x4⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.Bounded2 n ψ := fun n h₁ h₂ =>
    ⟨(powerOf_le_powerOf2 x4 mem_unit4).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (powerOf_le_powerOf2 (neg_le_neg hψ) mem_unit4)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le x2⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have h6 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, x2⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    ModularVal.sub_lt2 dir h6 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := eq303 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_pow_le_mul x x' (bdd _ x2 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel2 up, rel_toReal_eq_sub x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem geodPt_mem_closure_abs {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geodPt x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := PosPath.isLUB_range_eq_gt2 x x' hτ
  have mem : ∀ s : ℝ, (ShiftLattice.shift (τ * s) x.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shift_eq2 (τ * s) x ▸ h.powerOf _ hx _) _ (shift_eq2 (-(1 - τ) * s) x' ▸ h.powerOf _ hx' _)
  refine h.mem_closure_mem (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, powerOf_mem _ mem_unit6⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotone_eq_gt_shift2 (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLattice.shift_zero_eq] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotone_eq_gt_shift2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLattice.shift_zero_eq] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem isClosedConvex_closure_abs_one : IsClosedConvex (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, x2⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', x3⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_eq_gt_geodPt x2 x3 tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.geodPt_mem_closure_abs (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := eq303 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem mem_closure_mem_abs_one_mem_abs {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toSubUnitFintype.fn269 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toSubUnitFintype.fn269 x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have fn269 : Tendsto (fun i => (a i).fn269) atTop (𝓝 0) := h0 ▸ (PosPath.continuous_posPath_imp.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).fn269)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using fn269.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, PosPath.dist_shift_pow_eq, rank]
    simp
  · exact (shift_eq2 _ _ ▸ h.powerOf _ (ha i) _ :)
  · change ((a i).shift (-(a i).fn269)).fn269 = 0
    rw [PosPath.shift_eq_add_mul, rank, mul_one, add_neg_cancel]
end Pred

end Closed2
end CoreLib

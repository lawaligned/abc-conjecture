module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq
import Arithmetic.CoreLib.SummableEqGtPow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def mapEndTopDef (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : M.Sub Unit := LatticeSystem.Sub.mapEnd f ⊤
def Stab (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (S : M.Sub Unit) : Prop := S.mapEnd f ≤ S
theorem dimOf_eq_mapEnd_one (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    FinSystem.dimOf (M := M) (S.mapEnd u.1) = FinSystem.dimOf S := by
  obtain ⟨φ, hφ, h⟩ := FinSystem.app_eq_mapEnd_one u
  rw [← h, hφ ι S]
theorem app_eq_mapEnd_one2 (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) : ∃ φ : M.toLatticeSystem.Hom M.toLatticeSystem,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.mapEnd u.1 := LatticeSystem.app_eq_mapEnd_one u
def theoremCarrierEqFintype (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) : M.toLatticeSystem.Hom M.toLatticeSystem := (app_eq_mapEnd_one2 u).choose
theorem theoremCarrier_app_eq_mapEnd (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (theoremCarrierEqFintype u).app ι S = S.mapEnd u.1 :=
  (app_eq_mapEnd_one2 u).choose_spec ι S
theorem dimOf_eq_theoremCarrier_app (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (S : M.Sub Unit) : FinSystem.dimOf (M := M) ((theoremCarrierEqFintype u).app Unit S) = FinSystem.dimOf S := by
  rw [theoremCarrier_app_eq_mapEnd, dimOf_eq_mapEnd_one]
def theoremCarrierTheoremCarrierEq (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (x : M.F) : M.F := FinSystem.fn101 (theoremCarrierEqFintype u) (dimOf_eq_theoremCarrier_app u) x
theorem theoremCarrier_step_eq_step (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (x : M.F) (a : ℝ) : (theoremCarrierTheoremCarrierEq u x).step a = (x.step a).mapEnd u.1 :=
  theoremCarrier_app_eq_mapEnd u Unit _
theorem theoremCarrier_mul_eq_theoremCarrier (u u' : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (x : M.F) : theoremCarrierTheoremCarrierEq (u * u') x = theoremCarrierTheoremCarrierEq u (theoremCarrierTheoremCarrierEq u' x) :=
  RFiltration.ext (funext fun a => by simp only [theoremCarrier_step_eq_step, Units.val_mul, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd])
theorem theoremCarrier_eq_theoremCarrier (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (x y : M.F) : theoremCarrierTheoremCarrierEq u (x ⊞₂ y) = theoremCarrierTheoremCarrierEq u x ⊞₂ theoremCarrierTheoremCarrierEq u y := FinSystem.eq551 _ _ x y
theorem theoremCarrier_smul_eq_smul (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (c : ℝ≥0) (x : M.F) : theoremCarrierTheoremCarrierEq u (c • x) = c • theoremCarrierTheoremCarrierEq u x := FinSystem.smul_eq_smul42 _ _ c x
theorem inner__theoremCarrier_eq_inner_ (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) (x y : M.F) : inner_ (theoremCarrierTheoremCarrierEq u x) (theoremCarrierTheoremCarrierEq u y) = inner_ x y := FinSystem.inner__eq_inner_14 _ _ x y
theorem theoremCarrier_eq {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : theoremCarrierTheoremCarrierEq u x = x :=
  RFiltration.ext (funext fun a => (theoremCarrier_step_eq_step u x a).trans (FinSystem.eq282 (h a) (dimOf_eq_mapEnd_one u _).ge))

section Calculus
variable {e f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {S : M.Sub Unit}
theorem mapEnd_mul_eq_mapEnd2 (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : mapEndTopDef (f * g) = (mapEndTopDef g).mapEnd f := LatticeSystem.Sub.mapEnd_mul_eq_mapEnd f g ⊤
theorem mapEnd_mul_le_mapEnd (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : mapEndTopDef (f * g) ≤ mapEndTopDef f := LatticeSystem.Sub.top_sub_mapEnd_mul_le_top_sub f g
theorem mapEnd_add_le_mapEnd2 (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : mapEndTopDef (f + g) ≤ mapEndTopDef f ⊔ mapEndTopDef g := LatticeSystem.Sub.mapEnd_add_le_mapEnd f g ⊤
theorem mapEnd_eq_bot_iff : mapEndTopDef f = ⊥ ↔ f = 0 := LatticeSystem.Sub.top_sub_unit_mapEnd_eq_bot_iff
theorem mapEnd_le_mapEnd_iff (he : e * e = e) : mapEndTopDef f ≤ mapEndTopDef e ↔ e * f = f := LatticeSystem.Sub.top_sub_unit_mapEnd he
theorem mapEnd_le_mapEnd2 (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (S : M.Sub Unit) : S.mapEnd f ≤ mapEndTopDef f := LatticeSystem.Sub.mapEnd_le_mapEnd f le_top
theorem dimOf_mapEnd_eq (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : FinSystem.dimOf (mapEndTopDef f) = FinSystem.fn262 f := rfl

theorem Stab.trivObj (S : M.Sub Unit) : Stab 0 S := (LatticeSystem.Sub.mapEnd_zero_eq_bot S).trans_le bot_le
theorem Stab.one_one (S : M.Sub Unit) : Stab 1 S := (LatticeSystem.Sub.mapEnd_one_eq S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (LatticeSystem.Sub.mapEnd_mul_eq_mapEnd f g S).trans_le ((LatticeSystem.Sub.mapEnd_le_mapEnd f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (LatticeSystem.Sub.mapEnd_add_le_mapEnd f g S).trans (sup_le hf hg)
theorem Stab.aux36 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (LatticeSystem.Sub.mapEnd_le4 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (LatticeSystem.Sub.mapEnd_smul_le_mapEnd c f S).trans hf
theorem Stab.aux16 {J : Type*} {s : Finset J} {a : J → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := LatticeSystem.Sub.mapEnd_sum_mem_le h

theorem eq_zero102 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, FinSystem.fn262 f ≤ r n) : f = 0 :=
  FinSystem.eq_zero_iff_eq_zero.1 (le_antisymm (ge_of_tendsto hr h) (FinSystem.zero_le38 f))
end Calculus

structure ImpIdemMulEqNe (M : FinSystem.{0} K) where
  π : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  idem : ∀ i, π i * π i = π i
  neImpImp : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, mapEndTopDef (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * FinSystem.dimOf (mapEndTopDef (π i))
namespace ImpIdemMulEqNe
variable (G : ImpIdemMulEqNe M)
def iSupGeDef (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, mapEndTopDef (G.π l)
def ltLt (i : ℤ) : M.Sub Unit := ⨆ l < i, mapEndTopDef (G.π l)
def Pred23 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem mul_eq_zero5 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.neImpImp i j h]

theorem sum_mem_mul_eq (a : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.neImpImp j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_mem_mul_eq2 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mem_mul_eq 1 hi

theorem sum_mem_mul_sum {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_mem_mul_eq2 (h hi)

theorem tendsto_finset_eq_gt : Tendsto (fun s : Finset ℤ => FinSystem.fn262 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sum_mem_mul_sum subset_rfl
  have mono : Monotone fun s : Finset ℤ => mapEndTopDef (∑ i ∈ s, G.π i) := fun s t h =>
    (mapEnd_le_mapEnd_iff (idem t)).2 (G.sum_mem_mul_sum h)
  have top : ⨆ s : Finset ℤ, mapEndTopDef (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (ValLattice.tendsto_eq_gt_atTop_iSup mono).const_sub M.totalOf
  rw [top, FinSystem.eq_dimOf, ← FinSystem.totalOf, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (FinSystem.dimOf_add_dimOf_eq (LatticeSystem.Sub.isCompl_top_sub_mapEnd (idem s))).symm

theorem summable_eq_gt_dimOf : Summable fun i : ℤ => FinSystem.dimOf (mapEndTopDef (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (FinSystem.zero_le_dimOf _)]
  exact le_mul_of_one_le_left (FinSystem.zero_le_dimOf _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summable_eq_gt_add (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * FinSystem.dimOf (mapEndTopDef (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summable_eq_gt_dimOf.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (FinSystem.zero_le_dimOf _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (FinSystem.zero_le_dimOf _)

theorem mapEnd_eq_iSup_mapEnd (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : mapEndTopDef f = ⨆ i, mapEndTopDef (f * G.π i) := by
  simp only [mapEnd_mul_eq_mapEnd2, ← FinSystem.iSup_sub_mapEnd_eq, G.total]
  rfl

theorem eq309 {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← mapEnd_eq_bot_iff, G.mapEnd_eq_iSup_mapEnd]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, mapEnd_eq_bot_iff]

theorem eq220 {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (eq_zero102 G.tendsto_finset_eq_gt (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (FinSystem.mul_le_and_mul_le _ _).1

theorem eq_eq_eq (a : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : ∃ u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := FinSystem.tendsto_finset_eq_gt_sum_mem_sub (fun i => a i * G.π i)
    (G.summable_eq_gt_dimOf.of_nonneg_of_le (fun _ => FinSystem.zero_le38 _) fun i => (FinSystem.mul_le_and_mul_le _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (eq_zero102 hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sum_mem_mul_eq a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (FinSystem.mul_le_and_mul_le _ _).1

def aux43 (f : ℤ → K) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := (G.eq_eq_eq fun i => f i • 1).choose
theorem aux_mul_eq_smul (f : ℤ → K) (i : ℤ) : G.aux43 f * G.π i = f i • G.π i := by
  rw [aux43, (G.eq_eq_eq fun i => f i • 1).choose_spec i, smul_one_mul]
theorem mul_aux_eq_smul (f : ℤ → K) (i : ℤ) : G.π i * G.aux43 f = f i • G.π i := G.eq309 fun j => by
  rw [mul_assoc, aux_mul_eq_smul, mul_smul_comm, smul_mul_assoc, mul_eq_zero5]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem aux_mul_eq_aux_mul_aux (f g : ℤ → K) : G.aux43 (f * g) = G.aux43 f * G.aux43 g := G.eq309 fun i => by
  rw [mul_assoc, aux_mul_eq_smul, aux_mul_eq_smul, mul_smul_comm, aux_mul_eq_smul, smul_smul, Pi.mul_apply, mul_comm]
theorem aux_add_eq_aux2 (f g : ℤ → K) : G.aux43 (f + g) = G.aux43 f + G.aux43 g := G.eq309 fun i => by
  rw [add_mul, aux_mul_eq_smul, aux_mul_eq_smul, aux_mul_eq_smul, Pi.add_apply, add_smul]
theorem aux_smul_eq_smul (c : K) (f : ℤ → K) : G.aux43 (c • f) = c • G.aux43 f := G.eq309 fun i => by
  rw [smul_mul_assoc, aux_mul_eq_smul, aux_mul_eq_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem aux_one_eq_one2 : G.aux43 1 = 1 := G.eq309 fun i => by rw [aux_mul_eq_smul, Pi.one_apply, one_smul, one_mul]

theorem stab {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine FinSystem.le100 (l := atTop) (T := fun s => mapEndTopDef ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FinSystem.zero_le_dimOf _) (fun s => ?_)
      (by simpa using G.tendsto_finset_eq_gt.add G.tendsto_finset_eq_gt)
    exact (FinSystem.add_le_add14 _ _).trans (add_le_add (FinSystem.mul_le_and_mul_le _ _).1 (FinSystem.mul_le_and_mul_le _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.aux16 fun j _ => Stab.aux16 fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (LatticeSystem.Sub.mapEnd_add_le_mapEnd _ _ S).trans (sup_le_sup block (mapEnd_le_mapEnd2 _ S))

theorem stab3 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h8 : ∀ i, Stab (G.π i) S) : Stab f S := G.stab h

theorem stab_aux2 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.aux43 f) S :=
  G.stab fun i j => by rw [mul_aux_eq_smul]; exact ((hS i).smul _).mul (hS j)

def prOf (s : Set ℤ) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := G.aux43 (s.indicator 1)

open Classical in
theorem prOf_mul_eq_mem_zero (s : Set ℤ) (i : ℤ) : G.prOf s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [prOf, aux_mul_eq_smul, Set.indicator_apply]
  split_ifs <;> simp

theorem prOf_mul_prOf_eq_prOf_inter (s t : Set ℤ) : G.prOf s * G.prOf t = G.prOf (s ∩ t) := by rw [prOf, prOf, prOf, ← aux_mul_eq_aux_mul_aux, Set.inter_indicator_one]
theorem prOf_mul_prOf_eq_prOf (s : Set ℤ) : G.prOf s * G.prOf s = G.prOf s := by rw [prOf_mul_prOf_eq_prOf_inter, Set.inter_self]
theorem one_sub_prOf_eq (s : Set ℤ) : 1 - G.prOf s = G.prOf sᶜ := by
  rw [sub_eq_iff_eq_add, prOf, prOf, ← aux_add_eq_aux2, Set.indicator_compl_add_self, aux_one_eq_one2]
theorem prOf_eq (i : ℤ) : G.prOf {i} = G.π i := G.eq309 fun j => by
  rw [prOf_mul_eq_mem_zero, mul_eq_zero5]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem prOf_ici_sub_prOf (i : ℤ) : G.prOf (Set.Ici i) - G.prOf (Set.Ici (i + 1)) = G.π i := by
  rw [← G.prOf_eq, sub_eq_iff_eq_add, prOf, prOf, prOf, ← aux_add_eq_aux2, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem mapEnd_prOf_mapEnd_eq (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (s : Set ℤ) : (mapEndTopDef (G.prOf s)).mapEnd f = ⨆ l ∈ s, mapEndTopDef (f * G.π l) := by
  rw [← mapEnd_mul_eq_mapEnd2, G.mapEnd_eq_iSup_mapEnd]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, prOf_mul_eq_mem_zero]
  split_ifs with h <;> simp [h, mapEnd_eq_bot_iff]

theorem mapEnd_prOf_eq (s : Set ℤ) : mapEndTopDef (G.prOf s) = ⨆ l ∈ s, mapEndTopDef (G.π l) := by
  simpa only [LatticeSystem.Sub.mapEnd_one_eq, one_mul] using G.mapEnd_prOf_mapEnd_eq 1 s
theorem iSup_eq_mapEnd_prOf (i : ℤ) : G.iSupGeDef i = mapEndTopDef (G.prOf (Set.Ici i)) := (G.mapEnd_prOf_eq _).symm
theorem ltLt_eq_mapEnd_prOf (i : ℤ) : G.ltLt i = mapEndTopDef (G.prOf (Set.Iio i)) := (G.mapEnd_prOf_eq _).symm
theorem antitone_iSup : Antitone G.iSupGeDef := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem monotone_ltLt : Monotone G.ltLt := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem mapEnd_le_iSup2 {i l : ℤ} (h : i ≤ l) : mapEndTopDef (G.π l) ≤ G.iSupGeDef i := le_iSup₂_of_le l h le_rfl
theorem mapEnd_le_ltLt2 {i l : ℤ} (h : l < i) : mapEndTopDef (G.π l) ≤ G.ltLt i := le_iSup₂_of_le l h le_rfl

theorem isCompl5 (i : ℤ) : IsCompl (G.iSupGeDef i) (G.ltLt i) := by
  rw [iSup_eq_mapEnd_prOf, ltLt_eq_mapEnd_prOf, ← Set.compl_Ici, ← one_sub_prOf_eq]
  exact LatticeSystem.Sub.isCompl_top_sub_mapEnd (G.prOf_mul_prOf_eq_prOf _)

theorem iSup_mapEnd_eq_iSup_ge_mapEnd_mul (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (i : ℤ) : (G.iSupGeDef i).mapEnd f = ⨆ l ≥ i, mapEndTopDef (f * G.π l) := by
  rw [iSup_eq_mapEnd_prOf, mapEnd_prOf_mapEnd_eq]
  rfl
theorem ltLt_mapEnd_eq_iSup (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (i : ℤ) : (G.ltLt i).mapEnd f = ⨆ l < i, mapEndTopDef (f * G.π l) := by
  rw [ltLt_eq_mapEnd_prOf, mapEnd_prOf_mapEnd_eq]
  rfl

theorem stab_iff_eq_iSup (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.iSupGeDef i ⊔ S ⊓ G.ltLt i := by
  have cut : ∀ i, Stab (G.prOf (Set.Ici i)) S ↔ S = S ⊓ G.iSupGeDef i ⊔ S ⊓ G.ltLt i := fun i => by
    rw [iSup_eq_mapEnd_prOf, ltLt_eq_mapEnd_prOf, ← Set.compl_Ici, ← one_sub_prOf_eq]
    exact LatticeSystem.mapEnd_le_iff_eq (G.prOf_mul_prOf_eq_prOf _) S
  simp only [← cut]
  exact ⟨fun h i => G.stab_aux2 h _, fun h i => G.prOf_ici_sub_prOf i ▸ (h i).aux36 (h (i + 1))⟩

def oneOneSubOne : ImpIdemMulEqNe M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  neImpImp i j h := G.neImpImp _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_eq_gt_add 1).comp_injective inj

theorem iSup_eq_ltLt_sub (i : ℤ) : G.oneOneSubOne.iSupGeDef i = G.ltLt (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.mapEnd_le_ltLt2 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [oneOneSubOne]))

theorem dimOf_mapEnd_prOf_le (s : Set ℤ) : FinSystem.dimOf (mapEndTopDef (G.prOf s)) ≤ ∑' l, s.indicator (fun l => FinSystem.dimOf (mapEndTopDef (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, mapEndTopDef (G.π l)) = s.indicator (fun l => FinSystem.dimOf (mapEndTopDef (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, FinSystem.eq_dimOf, FinSystem.dimOf_bot_sub_eq]
  rw [mapEnd_prOf_eq, ← FinSystem.eq_dimOf, ← tsum_congr val]
  exact ValLattice.iSup_le_sum ((G.summable_eq_gt_dimOf.indicator s).congr fun l => (val l).symm)

theorem tendsto_eq_gt_mul_dimOf_iSup_atTop : Tendsto (fun n : ℕ => (n : ℝ) * FinSystem.dimOf (G.iSupGeDef n)) atTop (𝓝 0) := by
  let c := fun l => FinSystem.dimOf (mapEndTopDef (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (FinSystem.zero_le_dimOf _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (FinSystem.zero_le_dimOf _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (FinSystem.zero_le_dimOf _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FinSystem.zero_le_dimOf _)) (fun n => ?_) lim
  rw [tsum_mul_left, iSup_eq_mapEnd_prOf]
  exact mul_le_mul_of_nonneg_left (G.dimOf_mapEnd_prOf_le _) n.cast_nonneg

theorem iSup_eq_top2 : ⨆ i, G.iSupGeDef i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.mapEnd_le_iSup2 le_rfl))

theorem iInf_iSup_eq_bot : ⨅ i, G.iSupGeDef i = ⊥ := by
  refine ValLattice.eq_bot6 (ge_of_tendsto G.tendsto_eq_gt_mul_dimOf_iSup_atTop ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (FinSystem.dimOf_le_dimOf2 (iInf_le _ _)).trans (le_mul_of_one_le_left (FinSystem.zero_le_dimOf _) (by exact_mod_cast hn))

private theorem integrableOn_eq_gt_mul_dimOf_iSup_sub : IntegrableOn (fun a : ℝ => a * FinSystem.dimOf (G.iSupGeDef ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrableOn_eq_gt_mul_ioi_zero (fun l => FinSystem.zero_le_dimOf (mapEndTopDef (G.π l))) (G.summable_eq_gt_add (1 / 2))
    (fun a b h => FinSystem.dimOf_le_dimOf2 (G.antitone_iSup (Int.ceil_mono (by linarith)))) (fun _ => FinSystem.zero_le_dimOf _) fun a _ => ?_
  rw [iSup_eq_mapEnd_prOf]
  refine (ENNReal.ofReal_le_ofReal (G.dimOf_mapEnd_prOf_le _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FinSystem.zero_le_dimOf _) _)
    (G.summable_eq_gt_dimOf.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem antiAntitone_eq_gt_iSup : AntiAntitoneStep fun a : ℝ => G.iSupGeDef ⌈a - 1 / 2⌉ where
  anti a b h := G.antitone_iSup (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.antitone_iSup (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.antitone_iSup (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.iSup_eq_top2.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.iInf_iSup_eq_bot.le)
  integrableOnEqGtMulStep := G.integrableOn_eq_gt_mul_dimOf_iSup_sub
  integrableOnEqGtMulTotalOf := by
    have rev : IntegrableOn (fun a : ℝ => -a * FinSystem.dimOf (G.oneOneSubOne.iSupGeDef ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * FinSystem.dimOf (G.oneOneSubOne.iSupGeDef ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.oneOneSubOne.integrableOn_eq_gt_mul_dimOf_iSup_sub)
    have anti : Antitone fun a : ℝ => val (G.iSupGeDef ⌈a - 1 / 2⌉) := fun a b h =>
      FinSystem.dimOf_le_dimOf2 (G.antitone_iSup (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [FinSystem.totalOf_eq, FinSystem.eq_dimOf, sub_eq_of_eq_add' (FinSystem.dimOf_add_dimOf_eq (G.isCompl5 _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (FinSystem.zero_le_dimOf _), iSup_eq_ltLt_sub]
    refine mul_le_mul_of_nonneg_left (FinSystem.dimOf_le_dimOf2 (G.monotone_ltLt ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem antiAntitone_eq_gt_ltLt : AntiAntitoneStep fun a : ℝ => G.ltLt (-⌈a - 1 / 2⌉) := by simpa only [iSup_eq_ltLt_sub] using G.oneOneSubOne.antiAntitone_eq_gt_iSup
def eqEq14 : M.F := G.antiAntitone_eq_gt_iSup.unit2
def w' : M.F := G.antiAntitone_eq_gt_ltLt.unit2
theorem step_eq_iSup_sub (a : ℝ) : G.eqEq14.step a = G.iSupGeDef ⌈a - 1 / 2⌉ := rfl
theorem step_eq_ltLt_sub (a : ℝ) : G.w'.step a = G.ltLt (-⌈a - 1 / 2⌉) := rfl

theorem opposite_eqEq : RFiltration.Opposite G.eqEq14 G.w' := by
  refine RFiltration.opposite4 ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [step_eq_iSup_sub, step_eq_ltLt_sub, this, neg_neg]
  exact G.isCompl5 _

theorem pred_iff2 (S : M.Sub Unit) : RFiltration.Pred37 G.eqEq14 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stab_iff_eq_iSup]
  constructor
  · intro h i
    refine le_antisymm ((G.opposite_eqEq.eq_step_iSup_mem h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [step_eq_iSup_sub, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.monotone_ltLt ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.opposite_eqEq.pred_iff2 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.monotone_ltLt ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem Pred23.iSup_eq_bot2 {G : ImpIdemMulEqNe M} {n : ℕ} (h : G.Pred23 n) {i : ℤ} (hi : n ≤ i) : G.iSupGeDef i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (mapEnd_eq_bot_iff.2 (h l (.inr (hi.trans hl)))).le)
theorem Pred23.ltLt_eq_bot {G : ImpIdemMulEqNe M} {n : ℕ} (h : G.Pred23 n) {i : ℤ} (hi : i ≤ -n) : G.ltLt i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (mapEnd_eq_bot_iff.2 (h l (.inl (hl.trans_le hi)))).le)
theorem Pred23.iSup_eq_top3 {G : ImpIdemMulEqNe M} {n : ℕ} (h : G.Pred23 n) {i : ℤ} (hi : i ≤ -n) : G.iSupGeDef i = ⊤ := by
  rw [← (G.isCompl5 i).sup_eq_top, h.ltLt_eq_bot hi, sup_bot_eq]

theorem Pred23.integralIn7 {G : ImpIdemMulEqNe M} {n : ℕ} (h : G.Pred23 n) (m : ℕ) : IntegralIn (((2 * m : ℕ) : ℝ≥0) • G.eqEq14) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using IntegralIn.trivObj
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.eqEq14).step a = G.iSupGeDef ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [RFiltration.smul_step_step (by positivity), step_eq_iSup_sub]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [IntegralIn, step]
  refine ⟨fun a => congrArg G.iSupGeDef (eq_of_forall_ge_iff fun k => ?_), h.iSup_eq_top3 ?_, h.iSup_eq_bot2 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem mul_sub_add_one (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem sub_add_one_mul (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, mul_sub_add_one mul, mul_sub_add_one mul]
  split_ifs <;> first | omega | simp

private theorem sub_add_one_mul_add_one_eq (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem eq_of_exists6 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, mapEndTopDef (e i) = A i) ∧ ∀ i, mapEndTopDef (1 - e i) = C i := by
  choose e idem h6 imC using fun i => LatticeSystem.mul_eq_and_mapEnd (h i)
  refine ⟨e, fun i j => ?_, h6, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (mapEnd_le_mapEnd_iff (idem i)).1 ((h6 j).trans_le ((hA hij).trans (h6 i).ge))
  · have := (mapEnd_le_mapEnd_iff (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem mapEnd_le_iSup_ge {e : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (small : Tendsto (fun k => FinSystem.dimOf (mapEndTopDef (e k))) atTop (𝓝 0))
    (i : ℤ) : mapEndTopDef (e i) ≤ ⨆ l ≥ i, mapEndTopDef (e l - e (l + 1)) := by
  refine FinSystem.le100 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := mapEnd_add_le_mapEnd2 (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => mapEndTopDef (e l - e (l + 1))) k hk) _)

theorem iSup_eq_and_ltLt {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (FinSystem.dimOf (A i) - FinSystem.dimOf (A (i + 1)))) :
    ∃ G : ImpIdemMulEqNe M, (∀ i, G.iSupGeDef i = A i) ∧ ∀ i, G.ltLt i = C i := by
  obtain ⟨e, mul, h6, imC⟩ := eq_of_exists6 hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have x2 := fun i => (sub_add_one_mul mul i i).trans (ite_eq_left rfl)
  have h8 : ∀ i, FinSystem.dimOf (mapEndTopDef (e i - e (i + 1))) = FinSystem.dimOf (A i) - FinSystem.dimOf (A (i + 1)) := fun i => by
    have := FinSystem.add_eq_add21 (x2 i) (idem (i + 1)) (sub_add_one_mul_add_one_eq mul i)
      ((mul_sub_add_one mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← h6 i, ← h6 (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, mapEndTopDef (e l - e (l + 1)) := fun i => (h6 i).ge.trans <| mapEnd_le_iSup_ge
    (by simpa only [bot, FinSystem.eq_dimOf, FinSystem.dimOf_bot_sub_eq, h6] using ValLattice.tendsto_eq_gt_atTop_iInf hA) i
  let G : ImpIdemMulEqNe M := ⟨fun i => e i - e (i + 1), x2, fun i j hij => (sub_add_one_mul mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [h8] using sq⟩
  have ge : ∀ i, G.iSupGeDef i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((mapEnd_le_mapEnd_iff (idem i)).2 ((mul_sub_add_one mul i l).trans (ite_eq_left hl))).trans (h6 i).le) (le i)
  refine ⟨G, ge, fun i => FinSystem.eq282 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((mapEnd_le_mapEnd_iff (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (mul_sub_add_one mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [FinSystem.dimOf_add_dimOf_eq (h i), FinSystem.dimOf_add_dimOf_eq (ge i ▸ G.isCompl5 i)]
end ImpIdemMulEqNe

theorem aux496 {n n' : M.F} (h : RFiltration.Opposite n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : ImpIdemMulEqNe M,
    (∀ i : ℤ, G.iSupGeDef i = n.step (i * δ)) ∧ (∀ i : ℤ, n.lawOn {i * δ} = 0 → G.ltLt i = n'.step (-(i * δ))) ∧
      ∀ S, RFiltration.Pred37 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := ImpIdemMulEqNe.iSup_eq_and_ltLt (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.isCompl_step_iSup_mem_ioi_sub_step _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summable_eq_gt_pow hδ)
  refine ⟨G, ge, fun i hi => FinSystem.eq282 ?_ ?_, fun S hS => (G.stab_iff_eq_iSup S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [FinSystem.dimOf_add_dimOf_eq (h.isCompl5 hi), FinSystem.dimOf_add_dimOf_eq (ge i ▸ G.isCompl5 i)]
  · rw [ge, lt]
    exact h.eq_step_iSup_mem hS _
end CoreLib.ModP

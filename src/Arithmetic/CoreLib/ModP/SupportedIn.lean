module

public import Arithmetic.CoreLib.ModP.DependsOnRVOfRV
public import Arithmetic.CoreLib.TopMemBot.PowMulRelStep
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ : Type}

theorem ofCoords_eq_ofCoords_offPart (A I : Finset CoordIdx) : ofCoords (A \ I) = ofCoords A ⊔ offPart I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (NeZeroImp.ofCoords_le_ofCoords2 Finset.sdiff_subset) NeZeroImp.offPart_le_ofCoords2)
  refine (ofCoords A ⊔ offPart I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := ofCoords A) (NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := offPart I) (NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => ?_))
  split_ifs with h
  exacts [NeZeroImp.ofCoords_iff_mem_eq.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem offPart_eq_ofCoords_offPart2 (A I : Finset CoordIdx) : offPart (A \ I) = ofCoords I ⊓ offPart A := by
  refine le_antisymm (le_inf (fun a b e => NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => NeZeroImp.offPart_iff_not_mem_eq.1 e n (by simp [hn]))
    (NeZeroImp.offPart_le_offPart Finset.sdiff_subset)) fun a b e => NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [NeZeroImp.ofCoords_iff_mem_eq.1 e.1 n hI, NeZeroImp.offPart_iff_not_mem_eq.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem ofCoords_union_eq_ofCoords (I J : Finset CoordIdx) : ofCoords (I ∪ J) = ofCoords I ⊓ ofCoords J :=
  Setoid.ext fun _ _ => NeZeroImp.ofCoords_iff_mem_eq.trans (Finset.forall_mem_union.trans (and_congr NeZeroImp.ofCoords_iff_mem_eq NeZeroImp.ofCoords_iff_mem_eq).symm)
theorem offPart_union_eq_offPart (I J : Finset CoordIdx) : offPart (I ∪ J) = offPart I ⊔ offPart J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (NeZeroImp.offPart_le_offPart Finset.subset_union_left) (NeZeroImp.offPart_le_offPart Finset.subset_union_right))
  refine (offPart I ⊔ offPart J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := offPart I) (NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := offPart J) (NeZeroImp.offPart_iff_not_mem_eq.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, NeZeroImp.offPart_iff_not_mem_eq.1 e n (by simp [h, hn])]
theorem offPart_move_eq_offPart {g : Ren} {I I' : Finset CoordIdx} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (offPart I).move g.1 = offPart I := by
  have split : offPart I = ofCoords I' ⊓ offPart (I ∪ I') := by
    rw [← offPart_eq_ofCoords_offPart2, Finset.union_sdiff_cancel_right hd]
  rw [split, VarT.move_eq_move2, hg.ofCoords_move_eq_ofCoords_move.1, (hg.mono Finset.subset_union_right).ofCoords_move_eq_ofCoords_move.2]

theorem smul_step_eq_app (g : Ren) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem app_unit_mem_absExists {g : Ren} {J J' : Finset CoordIdx} (h₁ : (ofCoords J).move g.1 = ofCoords J')
    (h₂ : (offPart J).move g.1 = offPart J') {U : W.M.Sub Unit} (hU : U ∈ absExistsAnd VarPath.IsTame W.F J) :
    (W.act.hom g).app Unit U ∈ absExistsAnd VarPath.IsTame W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.aux68 g x a hx⟩

theorem absExists_isTame_subset_absExists {I J : Finset CoordIdx} (h : I ⊆ J) : absExistsAnd VarPath.IsTame W.F I ⊆ absExistsAnd VarPath.IsTame W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.tame2 h, e⟩

theorem app_unit_eq {g : Ren} {I J : Finset CoordIdx} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ absExistsAnd VarPath.IsTame W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.aux68 g x a hx, on.move_eq3 hg hd]

theorem MemExistsAbsExists.move {g : Ren} {I I' : Finset CoordIdx} (h₁ : (ofCoords I').move g.1 = ofCoords I)
    (h₂ : (offPart I').move g.1 = offPart I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : MemExistsAbsExists W I' S) :
    MemExistsAbsExists W I ((W.act.hom g).app ι S) := by
  refine FinSystem.app_mem_exists (W.fintypeSubDimOf g ι) (𝒰 := absExistsDisjoint W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).ofCoords_move_eq_ofCoords_move
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, app_unit_mem_absExists (J := (A ∪ J) \ I') ?_ ?_
    (absExists_isTame_subset_absExists (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [ofCoords_eq_ofCoords_offPart, ofCoords_eq_ofCoords_offPart, VarT.move_eq_move3, keep.1, h₂]
  · rw [offPart_eq_ofCoords_offPart2, offPart_eq_ofCoords_offPart2, VarT.move_eq_move2, keep.2, h₁]

theorem StepDefPred.move {g : Ren} {I I' : Finset CoordIdx} (h₁ : (ofCoords I').move g.1 = ofCoords I)
    (h₂ : (offPart I').move g.1 = offPart I) {y : W.M.F} (h : StepDefPred W I' y) : StepDefPred W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem topMem_exists_unit (𝒰 : Set (W.M.Sub Unit)) : TopMemBot (W.M.exists2 𝒰 Unit) :=
  ⟨FinSystem.mem_exists3 (.top _), FinSystem.mem_exists3 (.bot _), (FinSystem.closed2_eq_gt_exists 𝒰).sup, (FinSystem.closed2_eq_gt_exists 𝒰).inf,
    fun _ => FinSystem.mem_exists⟩

theorem zeroZero_abs_stepDef_and (I : Finset CoordIdx) : ZeroZero {y | StepDefPred W I y} ∧ IsClosed {y | StepDefPred W I y} :=
  have h := topMem_exists_unit (absExistsDisjoint W I)
  ⟨⟨h.zero_rFiltration_step_zero, fun c _ => h.smul_step_step c, fun _ hx _ hy => h.step_eq_step7 hx hy⟩, h.isClosed_rFiltration_abs_step⟩
theorem StepDefPred.mono {I J : Finset CoordIdx} {y : W.M.F} (h : StepDefPred W I y) (tendstoAtTop : J ⊆ I) : StepDefPred W J y :=
  fun t => FinSystem.aux333 (𝒰 := absExistsDisjoint W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left tendstoAtTop, hU.2⟩) (h t)
theorem StepDefPred.g {I I' : Finset CoordIdx} {y : W.M.F} (h : StepDefPred W I y) {g : Ren} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : StepDefPred W I (g • y) :=
  h.move (hg.move_eq3 hd.symm le_rfl) (offPart_move_eq_offPart hg hd)
theorem supportedIn3 {I : Finset CoordIdx} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.exists2 (absExistsAnd VarPath.IsTame W.F I) Unit) : SupportedIn I y := fun g _ hg hd =>
  RFiltration.ext (funext fun t =>
    FinSystem.app_eq4 (W.fintypeSubDimOf g Unit) (fun _ hU => app_unit_eq hg hd.symm hU) (h t))
theorem supportedIn4 {I : Finset CoordIdx} {x : VarPath CoordIdx} (h : x.Tame I) : SupportedIn I (W.F x) := fun g _ hg hd => by
  rw [smul_eq_move_one g ⟨I, h⟩, h.move_eq3 hg hd.symm]

theorem struct_absExists_isTame2 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : LatticeSystem.Struct70 W.fn143 ι S) :
    ∃ I, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset CoordIdx}, I ⊆ J →
      LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame W.F I) ι S → LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame W.F J) ι S :=
    fun hIJ => LatticeSystem.Struct70.mono fun _ hU => .gen (absExists_isTame_subset_absExists hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem struct_and_spread_lt {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, LatticeSystem.Struct70 W.fn143 ι T ∧ ModularVal.spread S T < ε :=
  (FieldSystem.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem dist_le_and_range (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset CoordIdx) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, fn129⟩ := Metric.dense_iff.1 (RFiltration.dense_rFiltration_abs_range (𝒟 := {S | LatticeSystem.Struct70 W.fn143 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => struct_and_spread_lt S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact struct_absExists_isTame2 (fn129 t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (absExists_isTame_subset_absExists (Finset.subset_biUnion_of_mem I mem) hU)
theorem SupportedIn.offPart {I I' : Finset CoordIdx} {y : W.M.F} (h : SupportedIn I y) (hd : Disjoint I' I) :
    StepDefPred W I' y := by
  intro t ε hε
  obtain ⟨T, hT, imp2⟩ := struct_and_spread_lt (y.step t) hε
  obtain ⟨J, tendstoAtTop⟩ := struct_absExists_isTame2 hT
  obtain ⟨σ, size, eq571, aux55, fix⟩ := eq_of_exists_perm I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := renaming_and_eq_and σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : Ren := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, aux55.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 aux55 (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, eq571, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).fn212 (fun U hU => .gen ?_) tendstoAtTop, ?_⟩
  · exact ⟨_, hJ', app_unit_mem_absExists (move J).1 (move J).2 hU⟩
  · rw [← hy, smul_step_eq_app]
    exact (FinSystem.spread_eq_sub_app (W.fintypeSubDimOf γ Unit) _ _).trans_lt imp2

end CoreLib.ModP

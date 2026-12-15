module

public import Arithmetic.CoreLib.ModP.DependsOnRVOfRV
public import Arithmetic.CoreLib.ModP.SupportedIn

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ : Type}

section Struct22
variable {I J : Finset CoordIdx}
private theorem ofCoords_tame (I : Finset CoordIdx) : (VarPath.F (ofCoords I)).Tame I := VarPath.tame4 le_rfl
private theorem leSub_top_tame (I : Finset CoordIdx) : (VarPath.leSubOne ⊤ I).Tame I := VarPath.leSub_tame le_top

private theorem add_eq15 (I J : Finset CoordIdx) :
    (VarPath.F (ofCoords I)).add (VarPath.F (ofCoords J)) = VarPath.F (ofCoords (I ∪ J)) := by
  funext t
  simp only [VarPath.add, VarPath.F, ofCoords_union_eq_ofCoords]
  split_ifs <;> simp
private theorem leSub_top_add_leSub (I J : Finset CoordIdx) : (VarPath.leSubOne ⊤ I).add (VarPath.leSubOne ⊤ J) = VarPath.leSubOne ⊤ (I ∪ J) := by
  funext t
  simp only [VarPath.add, VarPath.leSubOne, offPart_union_eq_offPart, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem ofRV_coordsOn_union_eq (hd : Disjoint I J) : ofRV W (coordsOn (I ∪ J)) = ofRV W (coordsOn I) ⊞₂ ofRV W (coordsOn J) :=
  (congrArg W.F (add_eq15 I J)).symm.trans (W.add I J _ _ (ofCoords_tame I) (ofCoords_tame J) hd)
theorem leSub_union_eq_leSub (hd : Disjoint I J) : leSubTopDef W (I ∪ J) = leSubTopDef W I ⊞₂ leSubTopDef W J :=
  (congrArg W.F (leSub_top_add_leSub I J)).symm.trans (W.add I J _ _ (leSub_top_tame I) (leSub_top_tame J) hd)
theorem opposite_ofRV_coordsOn_leSub (I : Finset CoordIdx) : RFiltration.Opposite (ofRV W (coordsOn I)) (leSubTopDef W I) := W.opposite_ofCoords_leSub_top I
private theorem struct_ofRV_coordsOn_leSub {x : VarPath CoordIdx} (h : x.Tame I) (hd : Disjoint I J) :
    Struct39 (ofRV W (coordsOn J)) (leSubTopDef W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.inner__eq_zero6 h (ofCoords_tame J) hd) (W.inner__eq_zero6 h (leSub_top_tame J) hd)).trans (add_zero 0)
theorem leSub_eq_ofRV_leSub_union (hd : Disjoint I J) : leSubTopDef W I = ofRV W (coordsOn J) ⊞₂ leSubTopDef W (I ∪ J) := by
  rw [leSub_union_eq_leSub hd, eq70 (ofRV W (coordsOn J))]
  exact (Struct39.aux340 ((eq70 _ _).trans (opposite_ofRV_coordsOn_leSub J)) (struct_ofRV_coordsOn_leSub (leSub_top_tame I) hd).symm).symm
theorem ofRV_coordsOn_eq_ofRV_coordsOn (hd : Disjoint I J) : ofRV W (coordsOn I) = ofRV W (coordsOn (I ∪ J)) ⊞₂ leSubTopDef W J := by
  rw [ofRV_coordsOn_union_eq hd]
  exact (Struct39.aux340 (opposite_ofRV_coordsOn_leSub J) (struct_ofRV_coordsOn_leSub (ofCoords_tame I) hd)).symm

private theorem average_eq_zero6 (I : Finset CoordIdx) : (ofRV W (coordsOn I)).average = 0 := (W.average_eq_zero_eq ⟨I, ofCoords_tame I⟩).1

theorem pred_ofRV_coordsOn_leSub {S : W.M.Sub Unit} (h : S ∈ W.M.exists2 (absExistsAnd VarPath.IsTame W.F I) Unit) :
    RFiltration.Pred37 (ofRV W (coordsOn I)) (leSubTopDef W I) S := by
  refine FinSystem.pred31 (opposite_ofRV_coordsOn_leSub I) (average_eq_zero6 I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.pred_ofCoords_leSub_top on (VarPath.trivObj_varPath_tame (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [VarPath.add_trivObj_eq] at this
theorem pred_ofRV_coordsOn_leSub2 {S : W.M.Sub Unit} (h : MemExistsAbsExists W I S) : RFiltration.Pred37 (ofRV W (coordsOn I)) (leSubTopDef W I) S := by
  refine FinSystem.pred31 (opposite_ofRV_coordsOn_leSub I) (average_eq_zero6 I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.pred_ofCoords_leSub_top VarPath.trivObj_varPath_tame on hd a
  rwa [VarPath.add_comm', VarPath.add_trivObj_eq] at this

theorem SupportedIn.pred5 [W.IsDense] {y : W.M.F} (h : SupportedIn I y) : RFiltration.Pred64 (ofRV W (coordsOn I)) (leSubTopDef W I) y := by
  obtain ⟨α, h₀, h₁⟩ := FieldSystem.IsDense.le24 (W := W)
  refine ((opposite_ofRV_coordsOn_leSub I).eq_pred_iff y).2 ((isClosed_abs_struct _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, imp2, -, fn129⟩ := dist_le_and_range y (half_pos hε)
  obtain ⟨D, hd, tendstoAtTop⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have opposite2 := opposite_ofRV_coordsOn_leSub (W := W) (I ∪ D)
  have cc := isClosedConvex_abs_struct opposite2
  have hz : Struct39 (ofRV W (coordsOn (I ∪ D))) (leSubTopDef W (I ∪ D)) z := (opposite2.eq_pred_iff z).1 fun t =>
    pred_ofRV_coordsOn_leSub (FinSystem.aux333 (absExists_isTame_subset_absExists tendstoAtTop) (FinSystem.mem_exists3 (fn129 t)))
  have top : RFiltration.Pred64 (ofRV W (coordsOn D)) (leSubTopDef W D) (ofRV W (coordsOn (I ∪ D))) := by
    have := W.pred_ofCoords_leSub_top (ofCoords_tame D) (ofCoords_tame I) hd.symm
    rwa [add_eq15, Finset.union_comm] at this
  have neg : RFiltration.Pred64 (ofRV W (coordsOn D)) (leSubTopDef W D) (leSubTopDef W (I ∪ D)) := by
    have := W.pred_ofCoords_leSub_top (leSub_top_tame D) (leSub_top_tame I) hd.symm
    rwa [leSub_top_add_leSub, Finset.union_comm] at this
  have aux25 := FinSystem.pred_proj_abs_struct h₀ h₁ (opposite_ofRV_coordsOn_leSub D) (average_eq_zero6 D) opposite2 top neg fun t => pred_ofRV_coordsOn_leSub2 (h.offPart hd.symm t)
  rw [(opposite_ofRV_coordsOn_leSub D).eq_pred_iff] at top neg aux25
  refine ⟨proj _ y, ?_, ((dist_proj_le_dist cc y hz).trans imp2).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, ofRV_coordsOn_eq_ofRV_coordsOn hd, leSub_eq_ofRV_leSub_union hd, eq70 (ofRV W (coordsOn D))]
  exact (aux447 ((eq70 _ _).trans (opposite_ofRV_coordsOn_leSub D)) opposite2 (Struct39.symm top) (Struct39.symm neg)).2 _ (Struct39.symm aux25)
    (proj_mem cc y)
end Struct22

namespace Struct4
theorem Is.top {B : Struct4} {Z : Omega → Γ} (h : B.Is Z) : B.top W = ofRV W Z := by rw [Struct4.top, ← h]; rfl
theorem ofRV_coordsOn_eq_ofRV_coordsOn (B : Struct4) : B.top W = B.g • ofRV W (coordsOn B.I) := by
  rw [ofRV, ker_coordsOn_eq_ofCoords, smul_eq_move_one B.g ⟨_, ofCoords_tame B.I⟩, VarPath.move_eq2]
  rfl
theorem opposite2 (B : Struct4) : RFiltration.Opposite (B.top W) (B.sub6 W) := by
  rw [ofRV_coordsOn_eq_ofRV_coordsOn]
  exact opposite_smul B.g (opposite_ofRV_coordsOn_leSub B.I)
theorem move_top_eq_smul (g : Ren) (B : Struct4) : (B.move g).top W = g • B.top W ∧ (B.move g).sub6 W = g • B.sub6 W := by
  rw [ofRV_coordsOn_eq_ofRV_coordsOn, ofRV_coordsOn_eq_ofRV_coordsOn]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem sub_eq_gt_le_sub_one_bot (B : Struct4) :
    B.sub6 W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.moveOneOffPart else ⊤ := by
  rw [Struct4.sub6, leSubTopDef, smul_eq_move_one B.g ⟨_, leSub_top_tame B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [VarPath.move, VarPath.leSubOne, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem sub_eq_sub9 {B B' : Struct4} (h : B.moveOneOffPart = B'.moveOneOffPart) : B.sub6 W = B'.sub6 W := by rw [sub_eq_gt_le_sub_one_bot, sub_eq_gt_le_sub_one_bot, h]
private theorem Pred49.congr {B B' : Struct4} (h : B.aux45 = B'.aux45) (h' : B.moveOneOffPart = B'.moveOneOffPart) {y : W.M.F} (hy : B.Pred49 W y) :
    B'.Pred49 W y := by
  have back : ∀ {Y Y' : VarT CoordIdx}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, VarT.move_mul, e, ← VarT.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := StepDefPred.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem pred_iff_pred3 {B B' : Struct4} (h : B.aux45 = B'.aux45) (h' : B.moveOneOffPart = B'.moveOneOffPart) (y : W.M.F) :
    B.Pred49 W y ↔ B'.Pred49 W y := ⟨Pred49.congr h h', Pred49.congr h.symm h'.symm⟩
theorem supported_top (B : Struct4) : B.Supported (B.top W) ∧ B.Supported (B.sub6 W) := by
  rw [Struct4.Supported, Struct4.Supported, ofRV_coordsOn_eq_ofRV_coordsOn, Struct4.sub6, inv_smul_smul, inv_smul_smul]
  exact ⟨supportedIn4 (ofCoords_tame B.I), supportedIn4 (leSub_top_tame B.I)⟩
private theorem le_ker_permute_inv {g : Ren} {Y : VarT CoordIdx} {Z : Omega → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (permute g⁻¹ Z) := by
  rw [← VarT.move_le_move_iff g.1, ker_permute_eq_move, ← VarT.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem Struct42.symm {B B₁ B₂ : Struct4} (h : B.Struct42 B₁ B₂) : B.Struct42 B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem Struct42.fn156 {B B₁ B₂ : Struct4} (h : B.Struct42 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.sub6 W = B₁.sub6 W ⊞₂ B₂.sub6 W ∧ B₁.sub6 W = B₂.top W ⊞₂ B.sub6 W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : Struct4} {I}, B.aux45 = (Struct4.mk g I).aux45 → B.top W = g • ofRV W (coordsOn I) := fun {B I} e => by
    rw [← ofRV_coordsOn_eq_ofRV_coordsOn ⟨g, I⟩, Struct4.top, Struct4.top, e]
  have neg : ∀ {B : Struct4} {I}, B.moveOneOffPart = (Struct4.mk g I).moveOneOffPart → B.sub6 W = g • leSubTopDef W I := sub_eq_sub9
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← smulEqSmul, ← smulEqSmul, ← smulEqSmul, ← ofRV_coordsOn_union_eq hd, ← leSub_eq_ofRV_leSub_union hd,
    ← leSub_union_eq_leSub hd]
  exact ⟨rfl, rfl, rfl⟩
theorem Struct42.on {B B₁ B₂ : Struct4} (h : B.Struct42 B₁ B₂) {y : W.M.F} (hy : B₁.Supported y) : B.Supported y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (iff2 v c y).2 (SupportedIn.mono ((iff2 v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem Struct42.offPart {B B₁ B₂ : Struct4} (h : B.Struct42 B₁ B₂) {y : W.M.F} (hy : B.Pred49 W y) : B₁.Pred49 W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (pred_iff_pred3 v₁ c₁ y).2 (StepDefPred.mono ((pred_iff_pred3 v c y).1 hy) Finset.subset_union_left)
theorem zeroZero_abs_pred_and (B : Struct4) : ZeroZero {y | B.Pred49 W y} ∧ IsClosed {y | B.Pred49 W y} := by
  obtain ⟨cone, closed⟩ := zeroZero_abs_stepDef_and (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, Struct4.Pred49, smul_zero_eq_zero3]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, Struct4.Pred49, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, Struct4.Pred49, smulEqSmul]
    exact cone.box _ hx _ hy
private theorem pred_top_sub {B : Struct4} {y : W.M.F}
    (h : RFiltration.Pred64 (ofRV W (coordsOn B.I)) (leSubTopDef W B.I) (B.g⁻¹ • y)) : RFiltration.Pred64 (B.top W) (B.sub6 W) y := by
  have := pred_smul5 B.g h
  rwa [smul_inv_smul, ← ofRV_coordsOn_eq_ofRV_coordsOn] at this
theorem pred58 {B : Struct4} {y : W.M.F} (h : B.Pred49 W y) : RFiltration.Pred64 (B.top W) (B.sub6 W) y :=
  pred_top_sub fun t => pred_ofRV_coordsOn_leSub2 (h t)
end Struct4

variable [W.IsDense]
theorem Struct4.Struct42.pred71 {B B₁ B₂ : Struct4} (h : B.Struct42 B₁ B₂) {y : W.M.F} (hy : B₂.Supported y) : B₁.Pred49 W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (Struct4.pred_iff_pred3 v₁ c₁ y).2 (SupportedIn.offPart ((Struct4.iff2 v₂ c₂ y).1 hy) hd)
theorem DependsOnRV.offPart {Z : Omega → Γ} {y : W.M.F} (h : DependsOnRV Z y) {B : Struct4} (eqGt5 : B.LocAndLe Z) : B.Pred49 W y := by
  obtain ⟨A, hA⟩ := (eqGt5.1.permute B.g⁻¹).aux258
  have on : VarT.Supported (Setoid.ker (permute B.g⁻¹ Z)) (A \ B.I) :=
    (ofCoords_eq_ofCoords_offPart A B.I).le.trans (sup_le hA (Struct4.le_ker_permute_inv eqGt5.2))
  exact ((h.smul B.g⁻¹).supportedIn5 (dependsOn_set_coordIdx_iff.2 on)).offPart Finset.disjoint_sdiff
theorem Struct4.pred_top_sub2 {B : Struct4} {y : W.M.F} (h : B.Supported y) : RFiltration.Pred64 (B.top W) (B.sub6 W) y :=
  Struct4.pred_top_sub (SupportedIn.pred5 h)
theorem Struct4.inner__eq_inner__add_inner_3 {B : Struct4} {x y : W.M.F} (hx : B.Supported x) (hy : B.Supported y) :
    inner_ (B.top W) (x ⊞₂ y) = inner_ (B.top W) x + inner_ (B.top W) y :=
  Struct39.inner__eq_inner__add_inner_2 B.opposite2 ((B.opposite2.eq_pred_iff x).1 (Struct4.pred_top_sub2 hx)) ((B.opposite2.eq_pred_iff y).1 (Struct4.pred_top_sub2 hy))
theorem inner__eq_inner__add_inner_3 [Fintype Γ] {E : Omega → Γ} (hE : IsUniform E) {x y : W.M.F} (hx : DependsOnRV E x) (hy : DependsOnRV E y) :
    inner_ (ofRV W E) (x ⊞₂ y) = inner_ (ofRV W E) x + inner_ (ofRV W E) y := by
  obtain ⟨E', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  rw [← hB.top]
  exact Struct4.inner__eq_inner__add_inner_3 (hx.on hB.ge) (hy.on hB.ge)

end CoreLib.ModP

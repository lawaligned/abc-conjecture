module

public import Arithmetic.CoreLib.JetTheory.SingleOneTheoremImpEq
import Arithmetic.CoreLib.JetTheory.IsComplBasisVecStructOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
def Over (𝒩 : Set (Struct50 p m)) (x : Ω.F) : Prop :=
  ∀ (M : FinSystem.{0} (Fbar p)) (Φ : Ω.toLatticeSystem.Hom M.toLatticeSystem) (h : FinSystem.FintypeSubDimOf Φ) (n : Struct66 M),
    (∀ N ∈ 𝒩, n.Pred64 (unitTheoremHom h (X.ζ N))) → n.Pred64 (unitTheoremHom h x)
def FinSystemZeroFbarHomTov747052 (𝒩 : Set (Struct50 p m)) (φ : LabelledNetwork Ω) : Prop :=
  ∀ (M : FinSystem.{0} (Fbar p)) (Φ : Ω.toLatticeSystem.Hom M.toLatticeSystem) (h : FinSystem.FintypeSubDimOf Φ) (n : Struct66 M),
    (∀ N ∈ 𝒩, n.Pred64 (unitTheoremHom h (X.ζ N))) → n.CommuteAuxDef (theoremHomTov747052 Φ φ)
variable {X} {𝒩 S2 : Set (Struct50 p m)} {x y : Ω.F} {φ ψ : LabelledNetwork Ω} {c : ℝ}
theorem Over.zeta {N : Struct50 p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [unitTheoremHom, FinSystem.eq551]
  exact n.opposite2.pred83 (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.trivObj : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [unitTheoremHom, FinSystem.zero_eq_zero29, ← MetricCone.zero_ge_zero_smul n.up]
  exact n.opposite2.pred_smul6 n.opposite2.pred87 0
theorem Over.twistBy {u : (LabelledNetwork Ω)ˣ} (hu : X.FinSystemZeroFbarHomTov747052 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (eqMapEndOne u • x) :=
  fun M Φ l n hn => by
    rw [unitTheorem_eqMap_smul_eq]
    exact Struct66.CommuteAuxDef.pred5 (hu M Φ l n hn) (h M Φ l n hn)
theorem FinSystemZeroFbarHomTov747052.one_one : X.FinSystemZeroFbarHomTov747052 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem FinSystemZeroFbarHomTov747052.mul (h : X.FinSystemZeroFbarHomTov747052 𝒩 φ) (h' : X.FinSystemZeroFbarHomTov747052 𝒩 ψ) : X.FinSystemZeroFbarHomTov747052 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem FinSystemZeroFbarHomTov747052.inv2 {u : (LabelledNetwork Ω)ˣ} (h : X.FinSystemZeroFbarHomTov747052 𝒩 u.1) : X.FinSystemZeroFbarHomTov747052 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => Struct66.CommuteAuxDef.inv2 (u := Units.map (theoremHomTov747052 Φ).toMonoidHom u) (h M Φ l n hn)
theorem FinSystemZeroFbarHomTov747052.aux43 {N : Struct66 Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.field98) (f : ℝ → Fbar p) : X.FinSystemZeroFbarHomTov747052 𝒩 (N.aux43 f) :=
  fun M Φ l n hn => by
    rw [N.theoremHom_aux_eq_map l]
    exact Struct66.commuteAux_aux (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem toLp_add_eq_toLp (k k' : ℕ →₀ ℤ) : (X.toLpDefSingleOne (k + k')).up = (X.toLpDefSingleOne k).up ⊞₂ (X.toLpDefSingleOne k').up := by
  have add : mulSum (k + k') = mulSum k + mulSum k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.fn162 ?_) (X.C.add_eq18 _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem toLp_zero_eq_zero : (X.toLpDefSingleOne 0).up = 0 := by
  refine .trans (congrArg X.C.fn162 ?_) X.C.zero_zero2
  have zero : mulSum 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem toLp_sub_eq_toLp (k : ℕ →₀ ℤ) : (X.toLpDefSingleOne (-k)).up = (X.toLpDefSingleOne k).field98 := by rw [toLp_sub_eq_toLp_sub]; rfl
private def carrierEqAbsOverAnd (X : ActSysActionStruct m Ω κ) (𝒩 : Set (Struct50 p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.toLpDefSingleOne k).up ∧ X.Over 𝒩 (X.toLpDefSingleOne (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, toLp_zero_eq_zero]; exact ⟨.trivObj, .trivObj⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, toLp_add_eq_toLp, toLp_add_eq_toLp]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem over_toLp_and_over {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → fn287 (basisVec l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.toLpDefSingleOne k).up ∧ X.Over 𝒩 (X.toLpDefSingleOne k).field98 := by
  rw [← toLp_sub_eq_toLp]
  change k ∈ carrierEqAbsOverAnd X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (carrierEqAbsOverAnd X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.singleOne_eq_basisVec l ▸ Over.zeta line
  · rw [toLp_sub_eq_toLp]
    exact X.singleOne_field_eq_one l ▸ Over.zeta off

private theorem pred_unitTheorem_and_unitTheorem (X : ActSysActionStruct m Ω κ) (g : fn85 p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : FinSystem.{0} (Fbar p)) (Φ : Ω.toLatticeSystem.Hom M.toLatticeSystem) (h : FinSystem.FintypeSubDimOf Φ) (n : Struct66 M),
      (∀ N ∈ {N | AndLeOr g l N}, n.Pred64 (unitTheoremHom h (X.ζ N))) ∧
      ∀ {N : Struct50 p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | AndLeOr g l N} x → n.Pred64 (unitTheoremHom h (x ⊞₂ X.ζ N)) ∧
        unitTheoremHom h (x ⊞₂ X.ζ (N ⊔ addMul (ModP.absEqGt g l) j)) = unitTheoremHom h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, opposite2, pred5⟩ := X.leAddOne g l j hj
  let n : Struct66 M := ⟨unitTheoremHom h (X.ζ (addMul (ModP.absEqGt g l) j)), o, opposite2⟩
  have off : ∀ N ∈ {N | AndLeOr g l N}, n.Pred64 (unitTheoremHom h (X.ζ N)) := fun N hN => pred5 N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.eq471 (.inl hN) (.inl (addMul4 _ _)) (NSAddMulLe.disjoint_addMul_addMul hN' j)]
  simp only [unitTheoremHom, FinSystem.eq551]
  exact (n.opposite2.eq463 (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section field70
variable {g : fn85 p m} {l j : ℕ} (hj : j ≤ m + 1) {N : Struct50 p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | AndLeOr g l N} x) (hy : X.Over {N | AndLeOr g l N} y)
include hj hN hN' hx hy
theorem aux418 (h : Eq7 (x ⊞₂ X.ζ (N ⊔ addMul (ModP.absEqGt g l) j)) (y ⊞₂ X.ζ (N ⊔ addMul (ModP.absEqGt g l) j)) c) :
    Eq7 (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, dimOf, n, -, add⟩ := pred_unitTheorem_and_unitTheorem X g l hj
  rw [← unitTheorem_iff dimOf, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (unitTheorem_iff dimOf).1 (h.aux340 n.opposite2 (add hN hN' hx).1 (add hN hN' hy).1)
theorem struct38 (hφ : X.FinSystemZeroFbarHomTov747052 {N | AndLeOr g l N} φ)
    (h : Struct55 φ (x ⊞₂ X.ζ (N ⊔ addMul (ModP.absEqGt g l) j)) (y ⊞₂ X.ζ (N ⊔ addMul (ModP.absEqGt g l) j)) c) :
    Struct55 φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, dimOf, n, off, add⟩ := pred_unitTheorem_and_unitTheorem X g l hj
  rw [← struct_theoremHom_unitTheorem_iff dimOf, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (struct_theoremHom_unitTheorem_iff dimOf).1
    (h.aux340 n.opposite2 (add hN hN' hx).1 (add hN hN' hy).1 (Struct66.commuteAux_iff_stab_step.1 (hφ M Φ dimOf n off)).2)
end field70
theorem aux145 (g : fn85 p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | AndLeOr g l N} x) (hy : ∀ l ∈ s, X.Over {N | AndLeOr g l N} y)
    (h : Eq7 (x ⊞₂ X.ζ (⨆ l ∈ s, addMul (ModP.absEqGt g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, addMul (ModP.absEqGt g l) (j l))) c) :
    Eq7 x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.field133.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (aux418 (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => addMul4 _ _
    · exact iSup₂_le fun a ha => (NSAddMulLe.addMul_le _ _).trans (NSAddMulLe.le178 g fun e => hl (e ▸ ha))

variable (X) in
def ExistsAtToLpUnit (k : ℕ →₀ ℤ) (B : Struct50 p m) : Prop := ExistsAtTopNamespace (X.toLpDefSingleOne k) p fun _ (_ : Unit) => X.ζ B
namespace ExistsAtToLpUnit
variable {k k' : ℕ →₀ ℤ} {B B' : Struct50 p m}
theorem existsAt5 (h : OrAtTopDef B) (e : Pred35 k B) : X.ExistsAtToLpUnit k B := ExistsAtTopNamespace.aux313 fun _ _ => X.toLp_pred h e
theorem add (h : X.ExistsAtToLpUnit k B) (h' : X.ExistsAtToLpUnit k' B) : X.ExistsAtToLpUnit (k + k') B := existsAt_toLp_add h h'
theorem aux453 (e : ℕ) (h : X.ExistsAtToLpUnit ((p ^ e : ℤ) • k) B) : X.ExistsAtToLpUnit k B := existsAt_toLp_unit_eq e h
theorem map {g : fn85 p m} (hg : EqEqSupportedAbsEq g k k') (hB : OrAtTopDef B) (h : X.ExistsAtToLpUnit k B) : X.ExistsAtToLpUnit k' (eqEq9 g B) := by
  have one3 := X.existsAt_theorem_eq_gt (g := g) h
  simp only [X.theorem_toLp_eq_toLp hg, X.smul_eq_eqEq g hB] at one3
  exact one3
theorem aux20 (hB : OrAtTopDef B) (hB' : OrAtTopDef B') (d : Disjoint B B') (h : X.ExistsAtToLpUnit k B) (h' : X.ExistsAtToLpUnit k B') :
    X.ExistsAtToLpUnit k (B ⊔ B') := by
  rw [ExistsAtToLpUnit, X.eq471 hB hB' d]
  exact ExistsAtTopNamespace.box h h'
private theorem swap {A : Struct50 p m} (n : Struct66 Ω) (hn : n.up = X.ζ A) (hA : OrAtTopDef A) (hB : OrAtTopDef B) (hB' : OrAtTopDef B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (pred5 : n.Pred64 (X.ζ B')) (up : (X.toLpDefSingleOne k).Pred64 n.up)
    (field138 : n.Pred64 (X.toLpDefSingleOne k).up ∧ n.Pred64 (X.toLpDefSingleOne k).field98) (h : X.ExistsAtToLpUnit k B) : X.ExistsAtToLpUnit k B' := by
  obtain ⟨c, hc⟩ := ExistsAtTopNamespace.box h (ExistsAtTopNamespace.aux313 fun _ _ => up)
  have auxMap_zero_auxMap_pow : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.field133.mod _ _ hB hA, X.field133.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => Struct66.Pred55.aux340 pred5 field138.1 field138.2 (auxMap_zero_auxMap_pow ▸ hD i)⟩
private theorem existsAt_erase {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ fn287 (basisVec a)) (h : X.ExistsAtToLpUnit k (B ⊔ B')) :
    X.ExistsAtToLpUnit (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := NSAddMulLe.eq_addMul line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (existsAt5 (.inl (hB.sup (addMul4 _ _))) (NSAddMulLe.pred_single off line (-k a)))
  rw [← erase] at hc
  have h6 := over_toLp_and_over (X := X) (𝒩 := {N | AndLeOr 1 a N}) (k := k.erase a) fun l hl =>
    NSAddMulLe.andLe_one_basisVec_struct fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf almostAll_add_eq_gt => ?_⟩
  have x2 := struct38 (g := 1) hj hB off .trivObj .trivObj (.aux43 h6.1 h6.2 f)
    (by rw [zero_eq10]; exact hD i f hf almostAll_add_eq_gt)
  simpa only [zero_eq10] using x2
theorem proj (hB : B.FG) (a : ℕ) (h : X.ExistsAtToLpUnit k B) : X.ExistsAtToLpUnit (k.erase a) (B.map (subLsingleComp a)) := by
  have line : (fn287 (basisVec a) : Struct50 p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ fn287 (basisVec a)) ⊓ hyp 1 a).FG := aux372 (hB.sup line) inf_le_left
  have adm : OrAtTopDef ((B ⊔ fn287 (basisVec a)) ⊓ hyp 1 a ⊔ B ⊓ fn287 (basisVec a)) := .inl (fg.sup (aux372 hB inf_le_left))
  rw [NSAddMulLe.map_subLsingle_eq_basisVec]
  refine existsAt_erase fg inf_le_right (B' := B ⊓ fn287 (basisVec a)) inf_le_right ?_
  exact swap (X.singleOneTheoremImpEq a) (X.singleOne_eq_basisVec a) (.inl line) (.inl hB) adm (NSAddMulLe.eq130 (NSAddMulLe.isCompl_basisVec_struct_one a) B)
    (NSAddMulLe.eq128 (NSAddMulLe.isCompl_basisVec_struct_one a) B) (X.toLp_pred adm (NSAddMulLe.pred_single inf_le_right inf_le_right 1))
    (X.toLp_pred_toLp_and k _).1 (X.toLp_pred_toLp_and _ k) h
theorem aux41 (hB : B.FG) (a : ℕ) (h : X.ExistsAtToLpUnit k B) : X.ExistsAtToLpUnit (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := aux372 hB inf_le_left
  have adm : OrAtTopDef (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ fn287 (basisVec a)) :=
    .inl (fg.sup (aux372 (Submodule.fg_span_singleton _) inf_le_right))
  refine existsAt_erase fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ fn287 (basisVec a)) inf_le_right ?_
  refine swap (X.singleOneTheoremImpEq a).sub6 (X.singleOne_field_eq_one a) (.inr (atTop4 1 a)) (.inl hB) adm ?_ ?_
    (X.toLp_pred adm (NSAddMulLe.pred_single inf_le_right inf_le_right 1)).symm (X.toLp_pred_toLp_and k _).2
    ⟨(X.toLp_pred_toLp_and _ k).1.symm, (X.toLp_pred_toLp_and _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact NSAddMulLe.eq130 (NSAddMulLe.isCompl_basisVec_struct_one a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact NSAddMulLe.eq128 (NSAddMulLe.isCompl_basisVec_struct_one a).symm B
theorem eq37 (h : X.ExistsAtToLpUnit k B) (ι : Type) : ExistsAtTopNamespace (X.toLpDefSingleOne k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end ExistsAtToLpUnit
end ActSysActionStruct

end CoreLib.JetTheory

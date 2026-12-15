module

public import Arithmetic.CoreLib.JetTheory.ImpFbarImp
import Arithmetic.CoreLib.JetTheory.AtTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

section Struct22

private def coordIdx (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def iSupMemAddMul (p m : ℕ) (s : Finset ℕ) : Struct50 p m := ⨆ l ∈ s, addMul (ModP.absEqGt 1 l) (m + 3 - l)

private def icoAddOmit (p m : ℕ) : Struct50 p m := iSupMemAddMul p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem iSup3 (s : Finset ℕ) : (iSupMemAddMul p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem smul_basisVec_vecPow_mem {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (basisVec l : VecPow p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem iSup_le_supported_set (s : Finset ℕ) : iSupMemAddMul p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (smul_basisVec_vecPow_mem (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem iSup_le_one {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : iSupMemAddMul p m s ≤ hyp 1 a := fun _ fn94 =>
  mem_one_iff_eq_zero.2 ((Finsupp.mem_supported' _ _).1 (iSup_le_supported_set s fn94) a h)

omit [Fact p.Prime] in
private theorem icoAdd_le_one_zero : icoAddOmit p m ≤ hyp 1 0 := iSup_le_one (by simp)

omit [Fact p.Prime] in
private theorem iSup_eq_addMul_basisVec {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    iSupMemAddMul p m s = addMul (basisVec a) (m + 3 - a) ⊔ iSupMemAddMul p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem addMul_add_sub_add {i : ℕ} (hi : i ≤ m + 1) (a : VecPow p m) : addMul a (m + 3 - (i + 2)) = fn287 (p ^ i • a) := by
  rw [addMul, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem field_zero_struct_eq (i a b : ℕ) : (field27 i a b 0 : Struct50 p m) = fn287 (p ^ i • basisVec a) ⊔ fn287 (p ^ (i + 1) • basisVec b) := by
  rw [field27, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem field_zero_struct_le (i a b : ℕ) : (field27 i a b 0 : Struct50 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [field_zero_struct_eq, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_basisVec_vecPow_mem (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (smul_basisVec_vecPow_mem (by simp) _))

omit [Fact p.Prime] in
private theorem icoAdd_eq_field_coordIdx {i : ℕ} (hi : i ≤ m) : icoAddOmit p m = field27 i (coordIdx m i) (coordIdx m (i + 1)) 0 ⊔
    iSupMemAddMul p m (((Finset.Ico 2 (m + 3)).erase (coordIdx m i)).erase (coordIdx m (i + 1))) := by
  rw [icoAddOmit, iSup_eq_addMul_basisVec (a := i + 2) (by simp; omega), addMul_add_sub_add (by omega), field_zero_struct_eq, coordIdx, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [coordIdx, ite_eq_left (by omega), iSup_eq_addMul_basisVec (a := i + 1 + 2) (by simp; omega), addMul_add_sub_add (by omega)]
  · rw [coordIdx, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, fn287, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem disjoint3 {v : VecPow p m} (fn94 : v 0 = 1) {N : Struct50 p m} (hN : N ≤ hyp 1 0) : Disjoint (fn287 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [fn94] using mem_one_iff_eq_zero.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem add_eq3 {v w : VecPow p m} {N : Struct50 p m} (hw : w ∈ N) : fn287 (v + w) ⊔ N = fn287 v ⊔ N := by
  have key : ∀ {v w : VecPow p m}, w ∈ N → fn287 (v + w) ⊔ N ≤ fn287 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem basisVec_vecPow_eq_zero {a b : ℕ} (h : a ≠ b) (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) (t : ι → Fbar p) :
    fn232 χ (basisVec b : VecPow p m) t a = 0 := by
  simp [fn232, Finsupp.single_eq_of_ne h]

end Struct22

namespace ActSysActionStruct
def ExistsAtEqGt (N : Struct50 p m) (x : impFbarImp p m ι) : Prop :=
  ExistsAtTopDiv p (fun D i => X.eq31 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (fn287 (basisVec 0)) ⊞₂ X.ζ N
variable {X} {N : Struct50 p m} {x y : impFbarImp p m ι}
theorem ExistsAtEqGt.trivObj : X.ExistsAtEqGt N (0 : impFbarImp p m ι) := ExistsAtTopDiv.aux409 fun D i => by rw [zero_impFbar_eq_basisVec]

private theorem ExistsAtEqGt.shift (h : OrAtTopDef N) (hN : N ≤ hyp 1 0) (hx : X.ExistsAtEqGt N x) (y : impFbarImp p m ι) :
    ExistsAtTopDiv p (fun D i => X.eq31 (y + x) D i ⊞₂ X.ζ N) fun D i => X.eq31 y D i ⊞₂ X.ζ N := by
  have e : ∀ z : impFbarImp p m ι, ExistsAtTopDiv p (fun D i => X.defEqLogRatioDef y D i • (X.eq31 z D i ⊞₂ X.ζ N))
      fun D i => X.eq31 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (ExistsAtTopDiv.aux409 fun D i => by rw [carrierEqAbs.smul_eq_smul, X.defEq_smul_eq y D i h hN]).trans ((X.existsAt_eq_gt_defEq y z).box (.aux37 _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((ExistsAtTopDiv.smul _ (ExistsAtTopDiv.trans hx ExistsAtEqGt.trivObj.symm)).trans e₀)

theorem ExistsAtEqGt.add (h : OrAtTopDef N) (hN : N ≤ hyp 1 0) (hx : X.ExistsAtEqGt N x) (hy : X.ExistsAtEqGt N y) : X.ExistsAtEqGt N (x + y) :=
  (hy.shift h hN x).trans hx

theorem ExistsAtEqGt.sub6 (h : OrAtTopDef N) (hN : N ≤ hyp 1 0) (hx : X.ExistsAtEqGt N x) : X.ExistsAtEqGt N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans ExistsAtEqGt.trivObj

variable (X)

private theorem existsAt_icoAdd_one_monoidAlgebra : X.ExistsAtEqGt (icoAddOmit p m) (fn232 (1 : monoidAlgebraDefSingleOne (ι → Fbar p)) (basisVec (coordIdx m 0))) := by
  have one : fn232 (1 : monoidAlgebraDefSingleOne (ι → Fbar p)) (basisVec (coordIdx m 0) : VecPow p m) = Finsupp.single 1 (basisVec 2) := by
    simpa [singleOneDefEqAdd, coordIdx, MonoidAlgebra.one_def] using smul_singleOne_eq_single (p := p) (m := m) (ι := ι) 1 1 (basisVec 2)
  have mem : (basisVec 2 : VecPow p m) ∈ icoAddOmit p m := by
    rw [icoAddOmit, iSup_eq_addMul_basisVec (a := 0 + 2) (by simp), addMul_add_sub_add (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : VecPow p m, v 0 = 1 → X.ζ (fn287 v) ⊞₂ X.ζ (icoAddOmit p m) = X.ζ (fn287 v ⊔ icoAddOmit p m) := fun _ fn94 =>
    (X.eq471 (.inl (Submodule.fg_span_singleton _)) (.inl (iSup3 _)) (disjoint3 fn94 icoAdd_le_one_zero)).symm
  rw [ExistsAtEqGt, one]
  refine ((X.existsAt_single_one_imp _).box (.aux37 _)).trans (.aux409 fun _ _ => ?_)
  change X.ζ (fn287 (basisVec 0 + (basisVec 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), add_eq3 mem]

section Step
variable {a b : ℕ} (s t : ι → Fbar p)

variable (a b) in
private def field29 (D : ℕ) (x : ι) : carrierEqAbs (Ω.Sub Unit) :=
  (X.fn231 a (basisVec b) D (t x))⁻¹ * X.fn231 a (basisVec b) D (s x + t x) * (X.fn231 a (basisVec b) D (s x))⁻¹

private theorem field_smul_eq (D : ℕ) (x : ι) (h : OrAtTopDef N) (hN : N ≤ hyp 1 a) : X.field29 a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.fn231 a (basisVec b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.smul_eq8 _ _ _ _ h hN).symm
  rw [field29, mul_smul, mul_smul, inv, X.smul_eq8 _ _ _ _ h hN, inv]

private theorem existsAt_eq_gt_field_smul_basisVec_add (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : monoidAlgebraDefSingleOne (ι → Fbar p)) :
    ExistsAtTopDiv p (fun D x => X.field29 a b s t D x • X.eq31 (fn232 χ (basisVec a)) D x)
      (X.eq31 (fn232 χ (basisVec a) + -fn232 (χ * def4 s t) (basisVec b))) := by
  have off : ∀ (χ' : monoidAlgebraDefSingleOne (ι → Fbar p)) {y : impFbarImp p m ι}, (∀ r, y r a = 0) → ∀ r, (fn232 χ' (basisVec b) + y : impFbarImp p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, basisVec_vecPow_eq_zero hab, hy, add_zero]
  have h₀ : ∀ r, (0 : impFbarImp p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.existsAt_eq_gt_basisVec_inv_smul_basisVec ha χ h₀ hb hab s
  have h₂ := X.existsAt_eq_gt_basisVec_smul_basisVec_add ha χ (off (-(singleOneDefEqAdd s * χ)) h₀) hb hab (s + t)
  have h₃ := X.existsAt_eq_gt_basisVec_inv_smul_basisVec ha χ (off (singleOneDefEqAdd (s + t) * χ) (off (-(singleOneDefEqAdd s * χ)) h₀)) hb hab t
  have e : fn232 (-(singleOneDefEqAdd t * χ)) (basisVec b) + (fn232 (singleOneDefEqAdd (s + t) * χ) (basisVec b) + (fn232 (-(singleOneDefEqAdd s * χ)) (basisVec b) + 0)) =
      -fn232 (χ * def4 s t) (basisVec b : VecPow p m) := by
    rw [add_zero, ← add_eq_add19, ← add_eq_add19, ← sub_eq_sub8, def4]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (fn232 χ (basisVec a))] at h₁
  exact (ExistsAtTopDiv.aux409 fun D x => by rw [field29, mul_smul, mul_smul]; rfl).trans
    ((ExistsAtTopDiv.smul _ ((ExistsAtTopDiv.smul _ h₁).trans h₂)).trans h₃)

private theorem existsAt_mul_def_basisVec (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : OrAtTopDef N) (hN : N ≤ hyp 1 0)
    (rel : ExistsAtTopDiv p (fun D x => X.field29 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : monoidAlgebraDefSingleOne (ι → Fbar p)}
    (hχ : X.ExistsAtEqGt N (fn232 χ (basisVec a))) : X.ExistsAtEqGt N (fn232 (χ * def4 s t) (basisVec b)) := by
  have eqGt5 : fn287 (basisVec 0 : VecPow p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_one_iff_eq_zero.2 (Finsupp.single_eq_of_ne ha))
  have one3 : X.ExistsAtEqGt N (fn232 χ (basisVec a) + -fn232 (χ * def4 s t) (basisVec b)) := by
    refine ((X.existsAt_eq_gt_field_smul_basisVec_add s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (ExistsAtTopDiv.aux409 fun D x => (carrierEqAbs.smul_eq_smul _ _ _).symm).trans ((ExistsAtTopDiv.smul _ hχ).trans ?_)
    refine (ExistsAtTopDiv.aux409 fun D x => ?_).trans ((ExistsAtTopDiv.aux37 _).box rel)
    rw [carrierEqAbs.smul_eq_smul, X.field_smul_eq s t D x (.inl (Submodule.fg_span_singleton _)) eqGt5]
  simpa using hχ.add h hN (one3.sub6 h hN)

private theorem existsAt_eq_gt_field {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    ExistsAtTopDiv p (fun D x => X.field29 (coordIdx m i) (coordIdx m (i + 1)) s t D x • X.ζ (icoAddOmit p m)) fun _ _ => X.ζ (icoAddOmit p m) := by
  have ne : coordIdx m i ≠ coordIdx m (i + 1) := by unfold coordIdx; split_ifs <;> omega
  have fg : (field27 i (coordIdx m i) (coordIdx m (i + 1)) 0 : Struct50 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [icoAdd_eq_field_coordIdx hi, X.eq471 (.inl fg) (.inl (iSup3 _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (field_zero_struct_le _ _ _) (iSup_le_supported_set _))]
  refine (ExistsAtTopDiv.aux409 fun D x => ?_).trans ((X.existsAt_eq_gt_basisVec_inv_mul_basisVec hi ne s t hst).box (.aux37 _))
  rw [carrierEqAbs.smul_eq_smul, X.field_smul_eq s t D x (.inl (iSup3 _)) (iSup_le_one (by simp)), field29]

end Step

private theorem existsAt_icoAdd_prod_mem (s t : ℕ → ι → Fbar p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.ExistsAtEqGt (icoAddOmit p m) (fn232 (∏ j ∈ Finset.range i, def4 (s j) (t j)) (basisVec (coordIdx m i))) := by
  induction i with
  | zero => exact X.existsAt_icoAdd_one_monoidAlgebra
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.existsAt_mul_def_basisVec _ _ ?_ ?_ ?_ (.inl (iSup3 _)) icoAdd_le_one_zero (X.existsAt_eq_gt_field _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold coordIdx; split_ifs <;> omega

private theorem existsAt_bot_basisVec_one {χ : monoidAlgebraDefSingleOne (ι → Fbar p)} (h : X.ExistsAtEqGt (icoAddOmit p m) (fn232 χ (basisVec 1))) : X.ExistsAtEqGt ⊥ (fn232 χ (basisVec 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : fn85 p m) l, AndLeOr 1 l (fn287 (basisVec 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (mem_one_iff_eq_zero.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, mem_one_iff_eq_zero.1 hu]))⟩
  refine ExistsAtTopDiv.box ?_ (.aux37 _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => aux145 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.over3 (line l (by omega)) (.inr ⟨atTop4 1 0, mem_one_iff_eq_zero.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => mem_one_iff_eq_zero.2 (basisVec_vecPow_eq_zero (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem existsAt_bot_prod_def (s t : Fin (m + 1) → ι → Fbar p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.ExistsAtEqGt ⊥ (fn232 (∏ j, def4 (s j) (t j)) (basisVec 1)) := by
  have e := X.existsAt_icoAdd_prod_mem (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, coordIdx, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.existsAt_bot_basisVec_one e

theorem existsAt_basisVec_one_basisVec {χ χ' : monoidAlgebraDefSingleOne (ι → Fbar p)} (h : χ - χ' ∈ span2 (ι → Fbar p) ^ (m + 1)) :
    ExistsAtTopDiv p (X.eq31 (fn232 χ (basisVec 1))) (X.eq31 (fn232 χ' (basisVec 1))) := by
  have adm : OrAtTopDef (⊥ : Struct50 p m) := .inl Submodule.fg_bot
  have fx : X.ExistsAtEqGt ⊥ (fn232 (χ - χ') (basisVec 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.ExistsAtEqGt ⊥ (fn232 ψ (basisVec 1))) ?_ ?_ ?_ ?_ (mem_closure_abs_exists m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.existsAt_bot_prod_def s t hst
    · rw [zero_monoidAlgebra_imp_fbar]; exact ExistsAtEqGt.trivObj
    · intro ψ ψ' _ _ hψ hψ'
      rw [add_eq_add19]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [sub_eq_sub8]; exact hψ.sub6 adm bot_le
  have e := fx.shift adm bot_le (fn232 χ' (basisVec 1))
  rw [← add_eq_add19, add_sub_cancel, X.field133.bot] at e
  simpa only [zero_eq] using e
end ActSysActionStruct

end CoreLib.JetTheory

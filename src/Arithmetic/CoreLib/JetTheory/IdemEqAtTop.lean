module

public import Arithmetic.CoreLib.JetTheory.ListVecPowImp
public import Arithmetic.CoreLib.JetTheory.StabStepAnd
import Arithmetic.CoreLib.JetTheory.AtTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ}

theorem eqEq_invFun_one_eq_one [Fact p.Prime] (a : ℕ) (u : VecPow p m) : eqEq9 (invFunEqSub a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : fn85 p m) a, (invFunEqSub a u).1 v = v := fun v fn94 => by
    rw [invFun_one_eq_add, mem_one_iff_eq_zero.1 fn94, zero_smul, add_zero]
  refine le_antisymm ?_ fun v fn94 => ⟨v, fn94, fix v fn94⟩
  rintro _ ⟨v, fn94, rfl⟩
  exact (fix v fn94).symm ▸ fn94

theorem invFun_one_basisVec_eq (a : ℕ) (u : VecPow p m) : (invFunEqSub a u).1 (basisVec a) = basisVec a + u.erase a := by
  rw [invFun_one_eq_add, Finsupp.single_eq_same, one_smul]

theorem invFun_erase_eq_invFun (a : ℕ) (u : VecPow p m) : invFunEqSub a (u.erase a) = invFunEqSub a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [invFun_one_eq_add, invFun_one_eq_add, Finsupp.erase_idem]

structure IdemEqAtTop (π : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m) : Prop where
  idem : ∀ v, π (π v) = π v
  field35 : ∀ᶠ l in atTop, π (basisVec l) = basisVec l
  centre : π (basisVec 0) = basisVec 0
  coord : ∀ v, π v 0 = v 0

namespace IdemEqAtTop
variable {π : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} (h : IdemEqAtTop π)
include h

theorem sub_mem_ker (v : VecPow p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isCompl5 : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ fn94 ⟨w, rfl⟩
    rw [← h.idem w]; exact fn94
  · exact Submodule.mem_sup.2 ⟨_, h.sub_mem_ker v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem atTop_range : AtTopBasisVecMem (LinearMap.range π) := h.field35.mono fun _ hl => ⟨_, hl⟩

theorem ker2 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.field35
  refine Submodule.fg_def.2 ⟨(fun l => basisVec l - π (basisVec l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v fn94 => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.sub_mem_ker _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => basisVec l - π (basisVec l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w fn94 hw => rw [map_add, add_sub_add_comm]; exact add_mem fn94 hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 fn94] using key v

theorem zero_eq_zero14 {v : VecPow p m} (fn94 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 fn94, Finsupp.zero_apply]

theorem basisVec_zero_add_erase (v : VecPow p m) : π (basisVec 0 + v.erase 0) = basisVec 0 + (π v).erase 0 := by
  have e : ∀ w : VecPow p m, w.erase 0 = w - w 0 • basisVec 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem ker_eq_ker (x : VecPow p m) : fn287 x ⊔ LinearMap.ker π = fn287 (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.sub_mem_ker x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.sub_mem_ker x), by abel⟩

theorem disjoint3 {x : VecPow p m} (hx : x 0 = 1) : Disjoint (fn287 x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v fn94 hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 fn94
  have hc : c = 0 := by simpa [hx] using h.zero_eq_zero14 hv'
  rw [hc, zero_smul]
end IdemEqAtTop

theorem zMod_pow_add_one_of_exists_vecPow {β : Type} (𝔴 : List (VecPow p m × β)) :
    ∃ π : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m, IdemEqAtTop π ∧ ∃ z : List ((VecPow p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (basisVec q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra h6
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 h6⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → VecPow p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else basisVec n
  let π : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m := Finsupp.linearCombination _ f
  have h8 : ∀ n, π (basisVec n) = f n := fun n => by simp [π]
  have low : ∀ v : VecPow p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v fn94 => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (fn94 n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (basisVec n)) = π (basisVec n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [h8]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (basisVec n) = basisVec n := by rw [h8]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [h8]; exact dite_eq_right (by omega)
  · rw [h8]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (basisVec n) 0 = basisVec n 0
    rw [h8]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [h8, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem perm_and_map_eq {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨h6, hz', e''⟩ := ih' z' e'
    exact ⟨h6, hz.trans hz', e''⟩

namespace Struct66
variable {K : Type} [Field K] {M : FinSystem.{0} K} {n : Struct66 M} {u u₀ v v₀ : (LabelledNetwork M)ˣ}
def StabStepOneAnd (n : Struct66 M) (u u₀ : (LabelledNetwork M)ˣ) : Prop := n.StabStepAnd u.1 u₀.1 ∧ n.StabStepAnd u⁻¹.1 u₀⁻¹.1
theorem StabStepOneAnd.one_one : n.StabStepOneAnd 1 1 := ⟨StabStepAnd.one_one, StabStepAnd.one_one⟩
theorem StabStepOneAnd.inv2 (h : n.StabStepOneAnd u u₀) : n.StabStepOneAnd u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem StabStepOneAnd.mul (h : n.StabStepOneAnd u u₀) (h' : n.StabStepOneAnd v v₀) : n.StabStepOneAnd (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end Struct66

namespace ActSysActionStruct
variable [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ)

theorem theorem_invFun_zero_singleOne (v : VecPow p m) : X.theorem4 (invFunEqSub 0 v) (X.singleOneTheoremImpEq 0) = X.fn261 v := by
  rw [← X.zero_eq_singleOne_zero, X.theorem_eq_add_one (eqEq_invFun_one_eq_one 0 v) (invFun_one_basisVec_eq 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem invFun_zero_smul_basisVec (v : VecPow p m) : X.a (invFunEqSub 0 v) • X.ζ (fn287 (basisVec 0)) = (X.fn261 v).up := by
  rw [X.smul_eq_eqEq _ (.inl (Submodule.fg_span_singleton _)), eqEq_span_eq_span, Set.image_singleton, invFun_one_basisVec_eq]; rfl

theorem erase_eq (a : ℕ) (u : VecPow p m) (D : ℕ) (t : Fbar p) : X.fn231 a (u.erase a) D t = X.fn231 a u D t := by
  rw [fn231, fn231, invFun_erase_eq_invFun]

theorem powerOf_map_eq_gt (D : ℕ) (𝔴 : List (VecPow p m × Fbar p)) : X.powerOf D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.powerOf D 𝔴 := by
  simp only [powerOf, mapEqGtZeroOne, List.map_map, Function.comp_def, erase_eq]

variable {π : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} (h : IdemEqAtTop π)
def auxTheoremVecPow : Struct66 Ω := X.aux34 h.ker2 h.atTop_range h.isCompl5

theorem auxTheorem_tendstoEq (v : VecPow p m) : (X.auxTheoremVecPow h).TendstoEqGtSpreadStep (X.fn261 v).up (X.fn261 (π v)).up := by
  have one : ∀ w : VecPow p m, (basisVec 0 + w.erase 0 : VecPow p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : VecPow p m, OrAtTopDef (fn287 x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.auxTheoremVecPow h).TendstoEqGtSpreadStep (X.ζ (fn287 _)) (X.ζ (fn287 _))
  refine .tendstoEq (X.aux_pred _ _ _ (fg _) ?_) ((X.lawOn_eq_basisVec_zero (one _)).trans (X.lawOn_eq_basisVec_zero (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.basisVec_zero_add_erase v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.eq471 (fg _) (.inl h.ker2) (h.disjoint3 (one _)),
      ← X.eq471 (fg _) (.inl h.ker2) (h.disjoint3 (one _)), h.ker_eq_ker, h.basisVec_zero_add_erase]

theorem auxTheorem_tendstoEq_field (v : VecPow p m) : (X.auxTheoremVecPow h).TendstoEqGtSpreadStep (X.fn261 v).field98 (X.fn261 (π v)).field98 := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => mem_one_iff_eq_zero.2 (h.zero_eq_zero14 hw)
  refine .aux313 (x := X.ζ (hyp 1 0)) (X.aux_pred _ _ _ (.inr (atTop4 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.isCompl5.sup_eq_top, top_inf_eq]

theorem auxTheorem_stabStep_aux (v : VecPow p m) (f : ℝ → Fbar p) : (X.auxTheoremVecPow h).StabStepAnd ((X.fn261 v).aux43 f) ((X.fn261 (π v)).aux43 f) := by
  have pred5 : (X.fn261 v).Pred64 (X.ζ (LinearMap.ker π)) :=
    X.pred76 v (.inl h.ker2) fun _ hw => mem_one_iff_eq_zero.2 (h.zero_eq_zero14 hw)
  exact Struct66.StabStepAnd.aux43 (m := X.auxTheoremVecPow h) pred5 (X.auxTheorem_tendstoEq h v) (X.auxTheorem_tendstoEq_field h v) f

theorem auxTheorem_stabStep_tor (v : VecPow p m) (D : ℕ) (t : (Fbar p)ˣ) :
    (X.auxTheoremVecPow h).StabStepOneAnd ((X.fn261 v).tor p D t) ((X.fn261 (π v)).tor p D t) :=
  ⟨X.auxTheorem_stabStep_aux h v _, by rw [← map_inv, ← map_inv]; exact X.auxTheorem_stabStep_aux h v _⟩
end ActSysActionStruct

end CoreLib.JetTheory

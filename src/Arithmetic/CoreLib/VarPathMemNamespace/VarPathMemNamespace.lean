module

public import Arithmetic.CoreLib.Struct.OneOneEqPairedSub

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace CoreLib

variable {N : Type} [Alphabet N] {Q : VarPath N → Prop} {J f : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N} {ρ κ ρ' κ' : Type}

structure VarPathMemNamespace (Q : VarPath N → Prop) where
  x : VarPath N
  mem : Q x
  β : ℝ

namespace VarPathMemNamespace
instance : Preorder (VarPathMemNamespace Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def fn210 (ϑ : ℝ) (l : VarPathMemNamespace Q) : VarPathMemNamespace Q := ⟨l.x, l.mem, l.β + ϑ⟩
def eqGtEq6 (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) : ImpImp4 N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def fn69 (f : ImpImpImpStructure N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) : ℝ :=
  f ((eqGtEq6 v l).window φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem eq_eqGt_window_add [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) :
    fn69 f φ v l = f ((eqGtEq6 v l).window φ) + Fintype.card ρ * φ := by
  unfold fn69
  congr!

variable (hz : Q VarPath.trivObj) (h : Struct52 Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem window_andAnd [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) : ((eqGtEq6 v l).window φ).AndAnd Q :=
  ImpImp4.window_andAnd hz (fun i => (l i).mem) φ
include h

theorem eq_gt_trivObj_eq [DecidableEq ρ] (φ : ℝ) :
    f (ImpImp4.fn264 (fun _ : ρ => VarPath.trivObj) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem eq_zero2 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) : fn69 f φ v l = 0 := by
  classical
  have hd : (ImpImp4.fn264 (fun _ : ρ => VarPath.trivObj) fun _ => -φ).AndAnd Q := ImpImp4.andAnd (fun _ => hz) _
  rw [eq_eqGt_window_add, ← h.eq342 (window_andAnd hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, eq_gt_trivObj_eq hz h, neg_add_cancel]

theorem aux64 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) :
    fn69 f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => fn210 (-φ) ⟨VarPath.trivObj, hz, 0⟩) =
      fn69 f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [eq_eqGt_window_add, eq_eqGt_window_add, le_antisymm
    (h.le209 (window_andAnd hz φ v l) (window_andAnd hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.le209 (window_andAnd hz φ' _ _) (window_andAnd hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [ImpImp4.window, eqGtEq6, fn210, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [ImpImp4.window, eqGtEq6, fn210]

theorem aux58 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) :
    fn69 f (φ - ϑ) v (fun i => fn210 ϑ (l i)) = fn69 f φ v l := by
  classical
  have e : (eqGtEq6 v fun i => fn210 ϑ (l i)).window (φ - ϑ) =
      ((eqGtEq6 v l).window φ).defRescaleByImpImp fun i => ((eqGtEq6 v l).window φ).β i + ϑ := by
    simp only [ImpImp4.window, ImpImp4.defRescaleByImpImp, eqGtEq6, fn210]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [eq_eqGt_window_add, eq_eqGt_window_add, e, h.raise _ _ (window_andAnd hz φ v l)]
  ring

theorem eqGt_window_fromCols_zero [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → VarPathMemNamespace Q) :
    (((eqGtEq6 v l).window φ).fn246 (fromCols w 0) ((eqGtEq6 v' l').window φ)).AndAnd Q ∧
    f ((eqGtEq6 (fromBlocks v w 0 v') (Sum.elim l l')).window φ) =
      f (((eqGtEq6 v l).window φ).fn246 (fromCols w 0) ((eqGtEq6 v' l').window φ)) := by
  have hb : (((eqGtEq6 v l).window φ).fn246 (fromCols w 0) ((eqGtEq6 v' l').window φ)).AndAnd Q :=
    (window_andAnd hz φ v l).fn246 (window_andAnd hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [ImpImp4.window, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.eq342 hb (window_andAnd hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [ImpImp4.window, ImpImp4.fn246, eqGtEq6, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem aux62 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → VarPathMemNamespace Q) :
    fn69 f φ (fromBlocks v 0 0 v') (Sum.elim l l') = fn69 f φ v l + fn69 f φ v' l' := by
  classical
  have e := h.add _ _ (window_andAnd hz φ v l) (window_andAnd hz φ v' l')
  rw [eq_eqGt_window_add, eq_eqGt_window_add, eq_eqGt_window_add, (eqGt_window_fromCols_zero hz h φ v l 0 v' l').2, fromCols_zero, ← ImpImp4.aux16, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem aux61 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → VarPathMemNamespace Q) : fn69 f φ v l + fn69 f φ v' l' ≤ fn69 f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := eqGt_window_fromCols_zero hz h φ v l w v' l'
  have := h.fn103 _ _ _ (window_andAnd hz φ v l) (window_andAnd hz φ v' l') hb
  rw [h.add _ _ (window_andAnd hz φ v l) (window_andAnd hz φ v' l')] at this
  rw [eq_eqGt_window_add, eq_eqGt_window_add, eq_eqGt_window_add, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem aux60 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) (q : Matrix κ κ' ℤ) (l' : κ' → VarPathMemNamespace Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : fn69 f φ (v * q) l' ≤ fn69 f φ v l := by
  classical
  rw [eq_eqGt_window_add, eq_eqGt_window_add, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (window_andAnd hz φ v l) (window_andAnd hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [ImpImp4.window, eqGtEq6, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem aux59 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q) :
    fn69 f φ (p * v) l ≤ fn69 f φ v l := by
  classical
  have hd : (ImpImp4.fn264 (fun _ : ρ => VarPath.trivObj) fun _ => -φ).AndAnd Q := ImpImp4.andAnd (fun _ => hz) _
  have hd' : (ImpImp4.fn264 (fun _ : ρ' => VarPath.trivObj) fun _ => -φ).AndAnd Q := ImpImp4.andAnd (fun _ => hz) _
  have hb := hd.fn246 (u := fromCols v 0) (window_andAnd hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [ImpImp4.window, one_apply], fun _ => rfl⟩
  have h₁ := h.fn103 _ _ _ hd (window_andAnd hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((window_andAnd hz φ v l).aux16 hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [ImpImp4.fn246, ImpImp4.aux16, ImpImp4.fn264, ImpImp4.window, eqGtEq6, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [ImpImp4.fn246, ImpImp4.aux16, ImpImp4.fn264, ImpImp4.window, eqGtEq6, one_apply])
  rw [h.add _ _ hd (window_andAnd hz φ _ l), eq_gt_trivObj_eq hz h] at h₁
  rw [h.add _ _ (window_andAnd hz φ v l) hd', eq_gt_trivObj_eq hz h] at h₂
  rw [eq_eqGt_window_add, eq_eqGt_window_add]
  linarith

theorem unit_eq_gt_one_eq_gt_eq (φ : ℝ) (l : VarPathMemNamespace Q) :
    fn69 f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (ImpImp4.paired l.x VarPath.trivObj (-φ - l.β)) - (-φ - l.β) := by
  rw [eq_eqGt_window_add, ← h.eq342 (window_andAnd hz φ _ fun _ => l) (ImpImp4.oneOne_andAnd l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.oneOne_eq_paired_sub l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end VarPathMemNamespace

theorem Struct52.le_paired (h : Struct52 Q f) {x x' : VarPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (ImpImp4.paired x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.le209 (ImpImp4.oneOne_andAnd hx hx' 0 ϑ) (ImpImp4.andAnd (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem FintypeDecidableEqFintype.tendsto_eq_gt_unit_eq_gt (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) (hf : FintypeDecidableEqFintype Q J f) (l : VarPathMemNamespace Q) :
    Tendsto (fun φ => VarPathMemNamespace.fn69 f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (VarPathMemNamespace.unit_eq_gt_one_eq_gt_eq hQ.zero hf.field133 φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.field133.le_paired l.mem hQ.zero _))
    (fun φ => (hf.paired_le2 hQ h l.mem _).1) ((tendsto_integralMax_atTop_zero _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def FintypeDecidableEqFintype.eqTrivObjZero (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ) (hf : FintypeDecidableEqFintype Q J f) : ImpMonotoneLe (VarPathMemNamespace Q) where
  o := ⟨VarPath.trivObj, hQ.zero, 0⟩
  sh := VarPathMemNamespace.fn210
  monotone2 _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  add_add _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  zero8 _ := ⟨rfl, (add_zero _).le⟩
  leLe _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := VarPathMemNamespace.fn69 f
  eq_zero2 φ := VarPathMemNamespace.eq_zero2 hQ.zero hf.field133 φ
  aux64 _ _ hφ := VarPathMemNamespace.aux64 hQ.zero hf.field133 hφ
  aux58 φ ϑ := VarPathMemNamespace.aux58 hQ.zero hf.field133 φ ϑ
  aux62 φ := VarPathMemNamespace.aux62 hQ.zero hf.field133 φ
  aux60 φ := VarPathMemNamespace.aux60 hQ.zero hf.field133 φ
  aux59 φ := VarPathMemNamespace.aux59 hQ.zero hf.field133 φ
  aux61 φ := VarPathMemNamespace.aux61 hQ.zero hf.field133 φ
  tendsto_eq_gt_unit_eq_gt := hf.tendsto_eq_gt_unit_eq_gt hQ h

end CoreLib

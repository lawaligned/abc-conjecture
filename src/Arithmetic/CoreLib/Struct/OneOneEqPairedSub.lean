module

public import Arithmetic.CoreLib.Closed2VarPathImp
public import Arithmetic.CoreLib.IntegrableOnIoiZero

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace CoreLib

variable {N : Type} [Alphabet N] {Q : VarPath N → Prop} {J f : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N}
  {ρ κ ρ' κ' : Type}

namespace ImpImp4
def window [DecidableEq ρ] (s : ImpImp4 N ρ κ) (φ : ℝ) : ImpImp4 N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => VarPath.trivObj, Sum.elim s.β fun _ => -φ⟩
def one_one2 (x : VarPath N) (β : ℝ) (x' : VarPath N) (β' : ℝ) : ImpImp4 N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem window_andAnd [DecidableEq ρ] {s : ImpImp4 N ρ κ} (hz : Q VarPath.trivObj) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.window φ).AndAnd Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [window, one_apply]⟩⟩
theorem oneOne_andAnd {x x' : VarPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (one_one2 x β x' β').AndAnd Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem andAnd [DecidableEq ρ] {x : ρ → VarPath N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (fn264 x β).AndAnd Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [fn264, one_apply]⟩⟩
theorem AndAnd.aux16 [DecidableEq ρ] [DecidableEq ρ'] {s : ImpImp4 N ρ κ} {s' : ImpImp4 N ρ' κ'} (h : s.AndAnd Q)
    (h' : s'.AndAnd Q) : (s.aux16 s').AndAnd Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [ImpImp4.aux16, fn246, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [ImpImp4.aux16, fn246, hi]⟩
theorem AndAnd.fn246 [DecidableEq ρ] [DecidableEq ρ'] {s : ImpImp4 N ρ κ} {s' : ImpImp4 N ρ' κ'} (h : s.AndAnd Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.fn246 u s').AndAnd Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [ImpImp4.fn246, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [ImpImp4.fn246, hi, hi']⟩
end ImpImp4

namespace Struct52
variable (h : Struct52 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem le209 {s : ImpImp4 N ρ κ} {s' : ImpImp4 N ρ' κ'} (hs : s.AndAnd Q) (hs' : s'.AndAnd Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (fn94 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (selMat ℤ e) (selMat ℤ e.symm) (selMat ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [selMat_mul_selMat_eq, e.symm_comp_self, selMat_imp_eq_one]
  · rw [selMat_mul_selMat_eq, e.self_comp_symm, selMat_imp_eq_one]
  · classical
    ext j i
    simp [mul_apply, selMat, fn94]
  · obtain rfl : i = c i' := by simpa [selMat] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem eq342 {s : ImpImp4 N ρ κ} {s' : ImpImp4 N ρ' κ'} (hs : s.AndAnd Q) (hs' : s'.AndAnd Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (fn94 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.le209 hs hs' e c fn94 hx fun i => (hβ i).le)
    (h.le209 hs' hs e.symm c.symm (by simp [fn94]) (by simp [hx]) (by simp [hβ]))

theorem oneOne_eq_paired_sub {x x' : VarPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (ImpImp4.one_one2 x β x' β') = f (ImpImp4.paired x x' (β' - β)) + β := by
  have e := h.raise (ImpImp4.one_one2 x 0 x' (β' - β)) β (ImpImp4.oneOne_andAnd hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [ImpImp4.one_one2, ImpImp4.defRescaleByImpImp]
  congr 2
  funext b
  cases b <;> simp

theorem oneOne_oneOne {x x' : VarPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (ImpImp4.one_one2 x β x' β') = f (ImpImp4.one_one2 x' β' x β) :=
  h.eq342 (ImpImp4.oneOne_andAnd hx' hx _ _) (ImpImp4.oneOne_andAnd hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem oneOne_eq4 {x : VarPath N} (hx : Q x) (β : ℝ) : f (ImpImp4.one_one2 x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := ImpImp4.andAnd (fun _ : Unit => hx) fun _ => β
  have ht := ImpImp4.oneOne_andAnd hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.le209 hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.le209 ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem update_add_le_add {s : ImpImp4 N ρ κ} (hs : s.AndAnd Q) [DecidableEq κ] (i : κ) {x' : VarPath N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (ImpImp4.one_one2 (s.x i) (s.β i) x' β') := by
  let a : ImpImp4 N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.AndAnd Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : ImpImp4 N Unit Unit := ImpImp4.fn264 (fun _ => s.x i) fun _ => s.β i
  have hd : d.AndAnd Q := ImpImp4.andAnd (fun _ => hs.1 i) _
  have ht := ImpImp4.oneOne_andAnd (hs.1 i) hx' (s.β i) β'
  have hb : (d.fn246 (fromCols 0 1) a).AndAnd Q :=
    hd.fn246 hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.le209 ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.fn103 d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.fn246 (fromCols 0 1) a) ≤ f ((ImpImp4.one_one2 (s.x i) (s.β i) x' β').aux16 s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.aux16 hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [ImpImp4.fn246, ImpImp4.aux16, ImpImp4.one_one2, d, a, ImpImp4.fn264, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [ImpImp4.fn246, ImpImp4.aux16, ImpImp4.one_one2, d, a, ImpImp4.fn264, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem le_add_sum_oneOne {s : ImpImp4 N ρ κ} (hs : s.AndAnd Q) {x' : κ → VarPath N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (ImpImp4.one_one2 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (ImpImp4.one_one2 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : ImpImp4 N ρ κ).AndAnd Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.update_add_le_add hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem le_window {s : ImpImp4 N ρ κ} (hz : Q VarPath.trivObj) (hs : s.AndAnd Q) (φ : ℝ) : f s ≤ f (s.window φ) :=
  h.le209 (ImpImp4.window_andAnd hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end Struct52

section Model
variable [DecidableEq N] (hQ : PlusImpIsTame Q)
include hQ

theorem PlusImpIsTame.paired_le2 (hp : ∀ I x x' ϑ, Q x → Q x' → VarPath.TameAndTame I x x' →
      f (ImpImp4.paired x x' ϑ) ≤ ϑ + integralMaxMul (VarPath.distOn I x x') ϑ) {x : VarPath N} (hx : Q x) (ϑ : ℝ) :
    f (ImpImp4.paired x VarPath.trivObj ϑ) - ϑ ≤ integralMaxMul x.norm ϑ ∧
      f (ImpImp4.paired VarPath.trivObj x ϑ) - ϑ ≤ integralMaxMul x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : VarPath.distOn I VarPath.trivObj x = VarPath.distOn I x VarPath.trivObj := by simp only [VarPath.distOn, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.tameAnd_trivObj
  have h₂ := hp I _ x ϑ hQ.zero hx hI.tameAnd_trivObj.symm
  rw [e] at h₂
  rw [hI.distOn_trivObj_eq_norm] at h₁ h₂
  constructor <;> linarith

variable (h : StructUnitFintype Q J Δ) (hf : FintypeDecidableEqFintype Q J f)
include h hf
omit hQ in
theorem FintypeDecidableEqFintype.paired_le (I : Finset N) (x x' : VarPath N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : VarPath.TameAndTame I x x') :
    f (ImpImp4.paired x x' ϑ) ≤ ϑ + integralMaxMul (VarPath.distOn I x x') ϑ :=
  (hf.le _ (ImpImp4.oneOne_andAnd hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem FintypeDecidableEqFintype.paired_le2 {x : VarPath N} (hx : Q x) (ϑ : ℝ) :
    f (ImpImp4.paired x VarPath.trivObj ϑ) - ϑ ≤ integralMaxMul x.norm ϑ ∧
      f (ImpImp4.paired VarPath.trivObj x ϑ) - ϑ ≤ integralMaxMul x.norm ϑ := hQ.paired_le2 (hf.paired_le h) hx ϑ

theorem FintypeDecidableEqFintype.tendsto_eq_gt_window [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : ImpImp4 N ρ κ} (hs : s.AndAnd Q) :
    Tendsto (fun φ => f (s.window φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.AndAnd Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : ImpImp4 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.AndAnd Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.field133.le209 hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.window φ) ≤ f s + ∑ j, integralMaxMul (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.field133.le_add_sum_oneOne hd (ImpImp4.window_andAnd hQ.zero hs.1 φ).1 (s.window φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, ImpImp4.window, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.field133.oneOne_eq4 (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.paired_le2 hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.field133.oneOne_oneOne (hs.1 _) hQ.zero, hf.field133.oneOne_eq_paired_sub hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.field133.le_window hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendsto_integralMax_atTop_zero (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end CoreLib

module

public import Arithmetic.CoreLib.Networks.EqGtElimTensorProd
public import Support.NSAux.Cone.IsCompactMemAbsOne

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3

structure Struct25 (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [eqZModInvFun : Fintype Z]
  [arg58 : Fintype W]
  [arg8 : Fintype V]
  [arg11 : DecidableEq V]
  [arg35 : ∀ v, Fintype (X v)]
  T : fn2 B Z W V X
  y : V → P

attribute [instance] Struct25.eqZModInvFun Struct25.arg58 Struct25.arg8 Struct25.arg11 Struct25.arg35

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem eqGt_add_eq_eqGt2 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : fn2 B Z' W' V' X')
    (S T : fn2 B Z W V X) : eqGtOne2 U (S + T) = eqGtOne2 U S + eqGtOne2 U T := by
  funext z w x; simp only [eqGtOne2, fn169, Pi.add_apply, mul_add]

theorem defTensor3 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : Eq16 (defTensorEqGt B c) y (defTensorEqGt B c') y :=
  Eq16.y''2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (EqImpEqImpEq.loc2 (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [defTensorEqGt, fn2.defTensorProdEq, sumMulSection, h]

namespace Struct25

instance : Mul (Struct25 P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, fn206 S.X T.X, eqGtOne2 S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (Struct25 P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, defTensorEqGt B 1, Empty.elim⟩⟩

abbrev fn288 (S : Struct25 P B) (T : fn2 B S.Z S.W S.V S.X) : Struct25 P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : Struct25 P B) : Prop := Eq16 S.T S.y T.T T.y

def size (S : Struct25 P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : Struct25 P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := Eq16.trans h h'
theorem Le.mul23 (h : S.Le T) (U : Struct25 P B) : (U * S).Le (U * T) := Eq16.eqGt_elim_y''_eqGt h
theorem mul24 (S T : Struct25 P B) : (S * T).Le (T * S) := Eq16.eqGt_elim_eqGt_elim
theorem Le.mul17 (h : S.Le T) (U : Struct25 P B) : (S * U).Le (T * U) := Eq16.eqGt_elim_y''_eqGt_elim h

theorem mul15 (S T U : Struct25 P B) : (S * T * U).Le (S * (T * U)) :=
  Eq16.aux40 (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => fn43 (fun v => a (.inl (.inl v))) (fn43 (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem mul21 (S T U : Struct25 P B) : (S * (T * U)).Le (S * T * U) :=
  (mul24 ..).trans <| ((mul24 T U).mul17 S).trans <| (mul15 U T S).trans <|
    (mul24 ..).trans ((mul24 T S).mul17 U)

theorem mul20 (S T U : Struct25 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (mul21 ..).trans (((mul24 S T).mul17 U).trans (mul15 ..))

theorem mul_one3 (S : Struct25 P B) : (S * 1).Le S :=
  Eq16.aux40 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem mul_one2 (S : Struct25 P B) : S.Le (S * 1) :=
  Eq16.aux40 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => fn43 a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem one_mul3 (S : Struct25 P B) : (1 * S).Le S := (mul24 ..).trans (mul_one3 S)
theorem one_mul2 (S : Struct25 P B) : S.Le (1 * S) := (mul_one2 S).trans (mul24 ..)

theorem one18 [Nonempty P] (S : Struct25 P B) (i c) : (S.fn288 (fn22 i c)).Le 1 :=
  (defTensor i c S.y Empty.elim).trans (defTensor3 c one_ne_zero _)

theorem one_le15 [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := ne_zero_iff_exists.1 h
  (defTensor3 1 h _).trans (defTensor2 S.T S.y Empty.elim z w x)

end Struct25

structure NonnegZeroLeMonoImp (f : Struct25 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : Struct25 P B) (T T' : fn2 B S.Z S.W S.V S.X), f (S.fn288 (T + T')) ≤ f (S.fn288 T) + f (S.fn288 T')

theorem NonnegZeroLeMonoImp.congr {f : Struct25 P B → ℝ} (h : NonnegZeroLeMonoImp f) {S T : Struct25 P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem NonnegZeroLeMonoImp.le_size_add_one [Nonempty P] {f : Struct25 P B → ℝ} (h : NonnegZeroLeMonoImp f) (S : Struct25 P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.fn288 (∑ i ∈ t, fn22 i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.fn288 0) 1 Eq16.trivObj
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.one18 i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← eq_sum_one] at this

theorem cone_struct_eq_gt [Nonempty P] : NSAux31.Cone (fun S : Struct25 P B => (S.size + 1 : ℝ)) {f | NonnegZeroLeMonoImp f} where
  closed := by
    have : {f : Struct25 P B → ℝ | NonnegZeroLeMonoImp f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : Struct25.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : Struct25 P B, ⋂ T, ⋂ T', {f | f (S.fn288 (T + T')) ≤ f (S.fn288 T) + f (S.fn288 T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.mul23 U), fun S T T' => by
    have := hf.3 (U * S) (eqGtOne2 U.T T) (eqGtOne2 U.T T')
    rwa [← eqGt_add_eq_eqGt2] at this⟩
  comm f hf S T U := NonnegZeroLeMonoImp.congr hf (Struct25.mul20 ..) (Struct25.mul20 ..)
  one f hf S := NonnegZeroLeMonoImp.congr hf S.mul_one3 S.mul_one2
  field34 f hf U := ⟨hf.1 U, NonnegZeroLeMonoImp.le_size_add_one hf U⟩

theorem eq_mul_log [Nonempty P] {G : ℝ} (hG : 0 < G) {g : Struct25 P B → ℝ} (h : NonnegZeroLeMonoImp g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : ImpFintypeDecidableEq P B G, ∀ S : Struct25 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : Struct25 P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (Struct25.one_le15 hS))
  have aux23 : ∀ S T : Struct25 P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (Eq16.ne_zero14 H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => aux23 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (Eq16.aux280 H) hS,
    fun y H hS => aux23 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (Eq16.aux282 H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (tensorProd_ne_zero hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (tensorProd_eqGt_elim S T y) (eqGt_elim_tensorProd S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (aux23 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (push_comp f T y) ((aux221 f T y).ne_zero14 hT))
      (aux23 ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (aux221 f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : Struct25.Le ⟨_, _, _, _, fn2.defTensorProdEq B T, y⟩ 1 :=
      Eq16.y''2 (T := defTensorEqGt B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (EqImpEqImpEq.loc2 (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [defTensorEqGt, fn2.defTensorProdEq, sumMulSection]
    rw [h.congr this (Struct25.one_le15 hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : fn2 B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end CoreLib.Networks.NSEq3

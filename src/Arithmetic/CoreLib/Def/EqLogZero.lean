module

public import Arithmetic.CoreLib.Def.PowerOfAddEqSumOfExists
public import Support.NSAux.Struct.MulFinGenPtBoolEq

@[expose] public section

open Finset

namespace CoreLib.Def

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : NSAux31.FinFintypeImpAttributeFin ℚ P → ℝ}

def pushVariableStruct (φ : NSAux31.FinFintypeImpAttributeFin ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (NSAux31.mulFinFintypeEq (push y T))

variable (h : NSAux31.Struct14 φ) (y : V → P)
include h

theorem zero_le_pushVariable (T : (∀ v, X v) → ℚ) : 0 ≤ pushVariableStruct φ y T := h.zero_le29 _

theorem pushVariable_zero_imp_eq : pushVariableStruct φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_pushVariable {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ pushVariableStruct φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.one_le15 _ (fun _ => t) ht

theorem pushVariable_le_pushVariable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : ExistsImpEq S T) : pushVariableStruct φ y S ≤ pushVariableStruct φ y T :=
  h.eq52 (H.push y)

theorem pushVariable_tensorProd_eq_pushVariable (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    pushVariableStruct φ y (tensorProd S T) = pushVariableStruct φ y S * pushVariableStruct φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.aux36 (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.aux36 (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem pushVariable_powerOf_eq_pushVariable (T : (∀ v, X v) → ℚ) (n : ℕ) : pushVariableStruct φ y (powerOf n T) = pushVariableStruct φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.aux36 (fun _ x i v => x v i) fun _ => rfl
  · exact h.aux36 (fun _ x v i => x i v) fun _ => rfl

theorem pushVariable_sum_mem_le {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    pushVariableStruct φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, pushVariableStruct φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [pushVariableStruct, this]
  exact h.aux16 s _

omit y in
theorem pushVariable_push_eq_pushVariable {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    pushVariableStruct φ y (push f T) = pushVariableStruct φ (y ∘ f) T :=
  le_antisymm (h.aux36 (fun _ x v => x (f v) v) fun _ => rfl) (h.aux36 (fun _ x _ => x) fun _ => rfl)

theorem pushVariable_le_one (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : pushVariableStruct φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [pushVariableStruct, this]
  exact h.mulFin_imp_eq_gt p T

theorem pushVariable_add_le_max [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    pushVariableStruct φ y (S + T) ≤
      max (pushVariableStruct φ y S) (pushVariableStruct φ y T) * pushVariableStruct φ y (allEq (A := Bool) (univ : Finset V)) := by
  set u := pushVariableStruct φ y (allEq (A := Bool) (univ : Finset V)) with hu
  set m := max (pushVariableStruct φ y S) (pushVariableStruct φ y T) with hm
  have hu1 : 1 ≤ u := one_le_pushVariable h y (allEq_eq_ne_zero _)
  have hm1 : 1 ≤ m := (one_le_pushVariable h y hS).trans (le_max_left ..)
  refine NSAux31.le277 (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := powerOf_add_eq_sum_of_exists S T n
  rw [← pushVariable_powerOf_eq_pushVariable h, hW]
  refine (pushVariable_sum_mem_le h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : pushVariableStruct φ y (allEq (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← pushVariable_powerOf_eq_pushVariable h]
    refine pushVariable_le_pushVariable h y ((existsImp_allEq_eq_allEq (B := Fin n → Bool) _ ?_).trans (existsImp_powerOf_allEq_eq _ n).2).eq52
    simpa using Nat.choose_le_two_pow n k
  refine (pushVariable_le_pushVariable h y (hres k)).trans ?_
  rw [pushVariable_tensorProd_eq_pushVariable h, pushVariable_tensorProd_eq_pushVariable h, pushVariable_powerOf_eq_pushVariable h, pushVariable_powerOf_eq_pushVariable h, mul_pow, mul_comm (m ^ n)]
  have hS0 := zero_le_pushVariable h y S
  have x2 := zero_le_pushVariable h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem log_pushVariable_eq_zero (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (pushVariableStruct φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, pushVariable_zero_imp_eq h, Real.log_zero]
  · rw [le_antisymm (pushVariable_le_one h y T hy) (one_le_pushVariable h y hT), Real.log_one]

omit y in
noncomputable def eqLogZero : ImpZeroImp P where
  val x := Real.log (pushVariableStruct φ x.y x.T)
  zero y := by rw [pushVariable_zero_imp_eq h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_pushVariable h y hS)) (pushVariable_le_pushVariable h y H)
  mul S T y hS hT := by
    rw [pushVariable_tensorProd_eq_pushVariable h, Real.log_mul (one_pos.trans_le (one_le_pushVariable h y hS)).ne'
      (one_pos.trans_le (one_le_pushVariable h y hT)).ne']
  push f T y _ := by rw [pushVariable_push_eq_pushVariable h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_pushVariable_eq_zero h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (one_le_pushVariable h y hS)
    have h2 := one_pos.trans_le (one_le_pushVariable h y hT)
    have h3 := one_pos.trans_le (one_le_pushVariable h y (allEq_eq_ne_zero (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_pushVariable h y hST)) (pushVariable_add_le_max h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (pushVariableStruct φ y S) (pushVariableStruct φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  impFintypeDecidableEqFintypeImp T y hy := log_pushVariable_eq_zero h y T hy

end CoreLib.Def

module

public import Arithmetic.CoreLib.Networks.InlFalseInl
public import Arithmetic.CoreLib.Networks.LogLeLog

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSTypeEqGt
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ} {j n : ℕ}
  {s : ImpImp4 BitIdx ρ κ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem eq150 {r r' : ρ} {i i' : κ} {ω ω' : CMFieldProperties I j}
    (h : absInlFalse4 s I E j r i ω = absInlFalse4 s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [absInlFalse4, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, CMFieldProperties.injective_bot_cMFieldProperties_imp ho.2⟩

theorem absInl_eq2 (r : ρ) (i : κ) (ω : CMFieldProperties I j) : eq21 s I E j (absInlFalse4 s I E j r i ω) = s.v r i := by
  rw [eq21, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (eq150 e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (eq150 e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (eq150 e).1.symm
  · simp

theorem eq_absInl_and_ne {z : BoolAbbrevFinset E → StructVariableDef ρ κ I j} (h : eq21 s I E j z ≠ 0) :
    ∃ r i ω, z = absInlFalse4 s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem integral4 : Integral (eq21 s I E j) := fun z => by
  rcases eq_or_ne (eq21 s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := eq_absInl_and_ne h
    exact ⟨s.v r i, absInl_eq2 r i ω⟩

def fn248 (r : ρ) (i : κ) : BoolAbbrevFinset E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem absInl_one_eq (r : ρ) (i : κ) (ω : CMFieldProperties I j) (v : BoolAbbrevFinset E) :
    (absInlFalse4 s I E j r i ω v).1 = fn248 r i v := by
  rcases v with (_ | _) | _ <;> rfl

def fn22 (s : ImpImp4 BitIdx ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → CMFieldProperties I j) (v : BoolAbbrevFinset E)
    (k : Fin n) : StructVariableDef ρ κ I j :=
  absInlFalse4 s I E j (r k) (i k) (ω k) v

structure TypeEqGt (s : ImpImp4 BitIdx ρ κ) (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, abs3 (fun a => a) (fun k => fn248 (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem abs_eq_gt_one (ω : Fin n → CMFieldProperties I j) (v : BoolAbbrevFinset E) :
    abs3 (fun a => a.1) (fn22 s E r i ω v) = abs3 (fun a => a) fun k => fn248 (r k) (i k) v :=
  funext fun _ => abs_eq_abs fun k => by rw [fn22, absInl_one_eq]

theorem TypeEqGt.eqGt_eq_prod (h : TypeEqGt s τ r i) (ω : Fin n → CMFieldProperties I j) :
    eqGtEq7 s I E j n τ (fn22 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [eqGtEq7, eq_powerOf _ _ fun v => (abs_eq_gt_one ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => absInl_eq2 (r k) (i k) (ω k)

theorem TypeEqGt.eqGt_ne_zero3 (h : TypeEqGt s τ r i) (ω : Fin n → CMFieldProperties I j) :
    eqGtEq7 s I E j n τ (fn22 s E r i ω) ≠ 0 := by
  rw [h.eqGt_eq_prod]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem typeEq_and_eq {z : BoolAbbrevFinset E → Fin n → StructVariableDef ρ κ I j} (h : eqGtEq7 s I E j n τ z ≠ 0) :
    ∃ r i ω, TypeEqGt s τ r i ∧ z = fn22 s E r i ω := by
  choose r i ω hz fn94 using fun k =>
    eq_absInl_and_ne (prod_ne_zero_iff.1 (powerOf_ne_zero3 h) k (mem_univ k))
  obtain rfl : z = fn22 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (abs_eq_gt_one ω v).symm.trans (abs_eq2 h v), fn94⟩, rfl⟩

theorem typeEq (h : eqGtEq7 s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → CMFieldProperties I j), TypeEqGt s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := typeEq_and_eq hz
  exact ⟨r, i, ω, ho⟩

theorem integral_eqGt : Integral (eqGtEq7 s I E j n τ) := fun z => by
  rcases eq_or_ne (eqGtEq7 s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := typeEq_and_eq h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.eqGt_eq_prod, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem TypeEqGt.along (h : TypeEqGt s τ r i) : abs3 (fun a => a) i = inlFalseInl τ := by
  funext c
  rw [inlFalseInl, ← h.type]
  exact abs_eq_abs fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem TypeEqGt.row (h : TypeEqGt s τ r i) : abs3 (fun a => a) r = fn27 τ := by
  funext c
  rw [fn27, ← h.type]
  exact abs_eq_abs fun _ => Sum.inr_injective.eq_iff.symm

end CoreLib.Networks.NSTypeEqGt

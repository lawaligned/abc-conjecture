module

public import Arithmetic.CoreLib.NSImpImp.ExpDefSumDivLe
public import Arithmetic.CoreLib.NSComapImpZero.ComapImpZeroImp

@[expose] public section

open Finset

namespace CoreLib.NSImpImp
open NSComapImpZero

theorem sum_eq_sum_div {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure ImpImp5 (P Z Ω : Type) [Fintype Ω] where
  O : MemSetImp
  F : ImpZeroImp P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.Struct19 O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ImpImp5
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ImpImp5 P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (defSumLogStruct B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (average D.F D.w D.σ (defSumLogStruct T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem zero_lt4 : 0 < D.G := by linarith [D.F.zero_le8 (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem zero_lt6 (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem tensorProd_eq_mul {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorProd B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem zero_eq6 : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem eq_exp_average_defSum {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (average D.F D.w D.σ (defSumLogStruct T id) / D.G) := by
  simp [u, h]

theorem zero_le7 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem le172 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : ExistsImpEq S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.zero_eq6.trans_le (D.zero_le7 T)
  rw [D.eq_exp_average_defSum hS, D.eq_exp_average_defSum (h.ne_zero14 hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ImpZeroImp.eq52 _ h id) (D.nonneg ω)) D.zero_lt4.le

theorem tensorProd_eq_mul2 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorProd S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show tensorProd (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, zero_eq6, zero_eq6, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show tensorProd S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, zero_eq6, zero_eq6, mul_zero]
  rw [D.eq_exp_average_defSum (tensorProd_ne_zero hS hT), D.eq_exp_average_defSum hS, D.eq_exp_average_defSum hT, average_defSum_tensorProd_eq _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem average_defSum_inl_comp (x : Struct33 P) : average D.F D.w D.σ (defSumLogStruct x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem push_inl_eq {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.eq_exp_average_defSum (push_ne_zero h _), average_defSum_push_eq D.F D.σ (defSumLogStruct B Sum.inl), φ, ← D.average_defSum_inl_comp (defSumLogStruct B id)]
  rfl

def ExistsFintypeImp (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem ExistsFintypeImp.self (h : Integral T) : D.ExistsFintypeImp T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem ExistsFintypeImp.mono (h : D.ExistsFintypeImp T r) (hr : r ≤ r') : D.ExistsFintypeImp T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem ExistsFintypeImp.zero_le29 (h : D.ExistsFintypeImp T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.zero_le7 _).trans hu

theorem ExistsFintypeImp.integral3 (h : D.ExistsFintypeImp T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem ExistsFintypeImp.add (h : D.ExistsFintypeImp T r) (h' : D.ExistsFintypeImp T' r') : D.ExistsFintypeImp (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem ExistsFintypeImp.aux286 (h : D.ExistsFintypeImp T r) (hW : ExistsImpEqGtDef W T) : D.ExistsFintypeImp W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, ExistsImpEqGtDef (fn15 (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (sum_mem_eq_sum4 ..), fun j => (hres j).integral3 (hS j),
    (sum_le_sum fun j _ => D.le172 (hres j).eq52).trans hu⟩

protected theorem ExistsFintypeImp.tensorProd (h : D.ExistsFintypeImp T r) (hW : Integral W) : D.ExistsFintypeImp (tensorProd T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorProd (S j) W, funext fun z => by simp [tensorProd, sum_mul], fun j => (hS j).tensorProd hW, ?_⟩
  simp only [tensorProd_eq_mul2, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.zero_le7 W)

variable [Nonempty P]

theorem ExistsFintypeImp.le {B : (∀ p, X p) → ℚ} (h : D.ExistsFintypeImp T r) (hB : B ≠ 0) (hle : ZeroLtImpExistsMem D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_eq_sum_div (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_eq_sum_div (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, zero_eq6])] at hu
  have hsum := exp_defSum_div_le D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.zero_lt4
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.eq_exp_average_defSum j.2]
  rfl

theorem ExistsFintypeImp.zeroLt_add {S S' : (∀ v, Y'' v) → ℚ} (h : D.ExistsFintypeImp T r) (h' : D.ExistsFintypeImp W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : ZeroLtImpExistsMem D.O S T) (hS' : ZeroLtImpExistsMem D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, ZeroLtImpExistsMem D.O (S + S') U ∧ D.ExistsFintypeImp U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.ExistsFintypeImp (R true) r := h.aux286 (ExistsImpEqGtDef.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.ExistsFintypeImp (R false) r' := h'.aux286 (ExistsImpEqGtDef.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : ExistsImpEq T (R true) := ExistsImpEq.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : ExistsImpEq W (R false) := ExistsImpEq.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := ZeroLtImpExistsMem.sum_boxProd (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.integral3, r₂.ne_zero14 hW⟩, h₁.integral3, r₁.ne_zero14 hT⟩)
    (Bool.forall_bool.2 ⟨hS'.zeroLt29 h₂.integral3 r₂, hS.zeroLt29 h₁.integral3 r₁⟩)
  obtain ⟨R', hR', hres⟩ := boxProd_eq_sum_and (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.aux286 (hres true)).add (h₂.aux286 (hres false))⟩

end ImpImp5

end CoreLib.NSImpImp

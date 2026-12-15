module

public import Arithmetic.CoreLib.NSImpImp.ExistsFintypeImp

@[expose] public section

open Finset

namespace CoreLib.NSImpImp.ImpImp5
open NSComapImpZero

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ImpImp5 P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def ExistsImpFintype (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ ZeroLtImpExistsMem D.O (tensorProd (push Sum.inl B) U) T ∧ D.ExistsFintypeImp T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem ExistsImpFintype.mono (h : D.ExistsImpFintype U r) (hr : r ≤ r') : D.ExistsImpFintype U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.zero_lt6 B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem ExistsImpFintype.zero_le29 (h : D.ExistsImpFintype U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.zero_le29 (D.zero_lt6 B)

variable [Nonempty P]

theorem ExistsImpFintype.eq52 {W : (∀ v, Y' v) → ℚ} (h : D.ExistsImpFintype U r) (hW : ExistsImpEq W U) : D.ExistsImpFintype W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.aux311 hT.integral3 ((ExistsImpEq.aux37 _).tensorProd hW), hT⟩

theorem integral_and_existsImp_and {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ ExistsImpEq T T' ∧ ExistsImpEq T' T := by
  obtain ⟨q, hq, hT⟩ := and_integral_smul T
  have := ExistsImpEq.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, ExistsImpEq.smul _ T⟩

theorem ExistsImpFintype.self (U : (∀ v, Y v) → ℚ) : D.ExistsImpFintype U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := integral_and_existsImp_and U
  refine ⟨fun _ => Unit, inferInstance, allEq univ, Y, inferInstance, T, integral_allEq_eq _, allEq_eq_ne_zero _,
    ZeroLtImpExistsMem.aux280 hT (ExistsImpEq.trans ?_ h₁), (ExistsFintypeImp.self hT).mono ?_⟩
  · exact ExistsImpEq.sub' (fun _ => Prod.snd) fun x => by simp [tensorProd, push, allEq]
  · rw [φ, D.F.twistBy]
    simpa using D.le172 h₂

theorem ExistsImpFintype.add (h : D.ExistsImpFintype U r) (h' : D.ExistsImpFintype U' r') : D.ExistsImpFintype (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.zero_le29)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.zero_le29)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h6, hle', hT'⟩ := h'
  have h8 : T ≠ 0 := fun e => tensorProd_ne_zero (push_ne_zero h0 _) hU (eq_zero35 (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => tensorProd_ne_zero (push_ne_zero h6 _) hU' (eq_zero35 (e ▸ hle'))
  have p₁ := hT.tensorProd (hB'.push Sum.inl)
  have p₂ := hT'.tensorProd (hB.push Sum.inl)
  have l₁ : ZeroLtImpExistsMem D.O (tensorProd (push Sum.inl (tensorProd B B')) U) (tensorProd T (push Sum.inl B')) :=
    (hle.tensorProd _ (hB'.push _)).aux311 p₁.integral3 <| ExistsImpEq.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : ZeroLtImpExistsMem D.O (tensorProd (push Sum.inl (tensorProd B B')) U') (tensorProd T' (push Sum.inl B)) :=
    (hle'.tensorProd _ (hB.push _)).aux311 p₂.integral3 <| ExistsImpEq.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [tensorProd, push]; ring
  obtain ⟨R, hR, x2⟩ := p₁.zeroLt_add p₂ (tensorProd_ne_zero h8 (push_ne_zero h6 _)) (tensorProd_ne_zero hne' (push_ne_zero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, tensorProd B B', _, inferInstance, R, hB.tensorProd hB', tensorProd_ne_zero h0 h6, ?_, x2.mono (le_of_eq ?_)⟩
  · rwa [show tensorProd (push Sum.inl (tensorProd B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.push_inl_eq h0, D.push_inl_eq h6, D.tensorProd_eq_mul h0 h6]
    ring

theorem ExistsImpFintype.existsImp_tensorProd_mul (h : D.ExistsImpFintype U r) (W : (∀ v, Y' v) → ℚ) : D.ExistsImpFintype (tensorProd W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := integral_and_existsImp_and W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.tensorProd hW
  refine ExistsImpFintype.eq52 (U := tensorProd W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.tensorProd _ hW).aux311 p.integral3 ?_, p.mono ?_⟩ (h₁.tensorProd (ExistsImpEq.aux37 U))
  · exact ExistsImpEq.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [tensorProd]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.le172 h₂) hT.zero_le29
      _ = _ := by ring

theorem ExistsImpFintype.existsImp_inv_mul {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.ExistsImpFintype (tensorProd (push Sum.inl T) U) r) :
    D.ExistsImpFintype U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := integral_and_existsImp_and T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.eq52 ((h₂.push Sum.inl).tensorProd (ExistsImpEq.aux37 U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.eq52 h₂ id) (D.F.eq52 h₁ id)]
  refine ⟨_, inferInstance, tensorProd B T', Y₁, _, R, hB.tensorProd hT', tensorProd_ne_zero hB0 (h₁.ne_zero14 h0),
    hle.aux311 hR.integral3 ?_, hR.mono (le_of_eq ?_)⟩
  · exact ExistsImpEq.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.tensorProd_eq_mul hB0 (h₁.ne_zero14 h0), hφ]
    field_simp [(D.zero_lt6 T).ne']

theorem ExistsImpFintype.existsImp_tensorProd3 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : ZeroLtImpExistsMem D.O S T) (h : D.ExistsImpFintype (tensorProd T U) r) :
    D.ExistsImpFintype (tensorProd S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := integral_and_existsImp_and U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.eq52 ((ExistsImpEq.aux37 T).tensorProd h₂)
  refine ExistsImpFintype.eq52 (U := tensorProd S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((ExistsImpEq.aux37 S).tensorProd h₁)
  have step := (hST.tensorProd _ ((hB.push Sum.inl).tensorProd hU')).trans hR.integral3 (hle.aux311 hR.integral3
    (ExistsImpEq.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.aux311 hR.integral3 (ExistsImpEq.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem ExistsImpFintype.one_le15 (h : D.ExistsImpFintype (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.aux311 hT.integral3 (ExistsImpEq.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.zero_lt6 B)).1 this

variable (D)

noncomputable def ν (U : NSAux31.FinFintypeImpAttributeFin ℚ (P ⊕ Z)) : ℝ := sInf {r | D.ExistsImpFintype U.f r}

variable {D} {A A' : NSAux31.FinFintypeImpAttributeFin ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem le189 (h : D.ExistsImpFintype A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => ExistsImpFintype.zero_le29 h⟩ h

theorem le170 (h : ∀ r', D.ExistsImpFintype A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, ExistsImpFintype.self A.f⟩ h

theorem le_mul16 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.ExistsImpFintype A.f r → D.ExistsImpFintype A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact le170 fun r hr => (div_le_iff₀' hc).2 (le189 (h r hr))

theorem monoImp : NSAux31.MonoImpLe D.ν where
  mono S T h := le170 fun _ hr => le189 (hr.eq52 h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine le170 fun r hr => ?_
    rw [sub_le_comm]
    exact le170 fun r' hr' => sub_le_iff_le_add'.2 (le189 (hr.add hr'))
  zero X _ := le_antisymm ((le189 (ExistsImpFintype.self _)).trans_eq D.zero_eq6) (le170 fun _ h => h.zero_le29)

theorem one_eq_one6 : D.ν 1 = 1 := by
  refine le_antisymm ((le189 (ExistsImpFintype.self _)).trans_eq ?_) (le170 fun _ h => h.one_le15)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.eq_exp_average_defSum h1).trans (by rw [average_defSum_imp_unit, zero_div, Real.exp_zero])

end CoreLib.NSImpImp.ImpImp5

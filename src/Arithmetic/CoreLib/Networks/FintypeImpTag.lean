module

public import Arithmetic.CoreLib.Networks.DimOfEqGtAux
public import Arithmetic.CoreLib.Networks.NonemptyZeroImp3

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace CoreLib.Networks.NSAux4
open LatticeSystem.Sub

theorem rel_add_rel_le2 (M : LatticeSystemRelFintypeSubImp.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toLatticeSystem.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.rel_eq_rel8 Y K, ← M.rel_eq_rel8 (X ⊔ K)]
    refine (M.rel_le_rel7 (sup_le_sup le_sup_left le_sup_left) K).trans (M.rel_le_rel_add_rel _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_eq_rel8 X K, ← M.rel_eq_rel8 Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.rel_le_rel3 _ (sup_le hY le_sup_right)) _)) _

theorem le35 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def FintypeImpTag2 (r₁ : FintypeImpTagNamespace C R) (r₂ : FintypeImpTagNamespace C' R') (r : FintypeImpTagNamespace (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def ZeroLeImpZeroEq (r : FintypeImpTagNamespace C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (fn162 0 fun _ => r₀) (Sum.elim (fn162 c a) (fn162 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (fn162 0 fun _ => r₀) (fn162 0 a) v + Fintype.card μ

def ZeroLeImp (r : FintypeImpTagNamespace C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (fn162 (-c) b) (fn162 0 fun _ : μ => r₀)) (fn162 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (fn162 0 b) (fn162 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : FintypeImpTagNamespace C R} {r₂ : FintypeImpTagNamespace C' R'} {r : FintypeImpTagNamespace (C × C') (R × R')}

theorem FintypeImpTag2.fn162 (h : FintypeImpTag2 r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (fn162 0 fun k : κ × κ' => (b k.1, b' k.2)) (fn162 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (fn162 0 b) (fn162 0 a) m * r₂.N (fn162 0 b') (fn162 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [NSAux4.fn162, Tag.mul, add_zero]
  rfl

theorem eq_exp_mul_zero {r : FintypeImpTagNamespace C R} (hs : r.Struct55) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fn162 c a) m : ℝ) = Real.exp c * r.N b (fn162 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [fn162, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {arg71 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : ZeroImpSubUnitImp r)

omit [DecidableEq μ] in
theorem tensor_comp_eq_gt_one_le_tensor (hb' : ∀ u j, r.FintypeImpTag3 (u, a' j) (u, arg71)) (h : ℝ) (k₀ : Tag (R × R')) :
    fn86 (v ⊗ₖ v') (ρ.U ∘ fn162 h fun i => (a i.1, a' i.2)) ≤
      fn86 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ fn162 h fun i => (a i.1, arg71)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine le_pow14 _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, fn162, e] using le96 ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem tensor_comp_eq_gt (hb : ∀ i u', r.FintypeImpTag3 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    fn86 (v ⊗ₖ v') (ρ.U ∘ fn162 h fun i => (a i.1, a' i.2)) ≤
      fn86 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ fn162 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine le_pow14 _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, fn162, e] using le96 ρ (hb i.1 (a' i.2)) h k₀

def elimEqGt11 (c₀ : C) (arg71 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, arg71)) fun i => (c₀, a' i.2)

theorem fromCols_tensor_one_matrix (h : ℝ) :
    fn86 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ fn162 h (elimEqGt11 c₀ arg71 a a' μ μ')) =
      fn86 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ fn162 h fun i => (a i.1, arg71)) ⊔
        fn86 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ fn162 h fun i => (c₀, a' i.2)) := by
  rw [← fromCols_elim_eq]
  congr 1
  funext i
  cases i <;> rfl

theorem fromCols_one_tensor_fromCols (h : ℝ) :
    fn86 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (fn162 h a) (fn162 0 fun _ : μ => c₀) i.1).mul (Sum.elim (fn162 h a') (fn162 0 fun _ : μ' => arg71) i.2)) ≤
      (fn86 (v ⊗ₖ v') (ρ.U ∘ fn162 (h + h) fun i => (a i.1, a' i.2)) ⊔
        fn86 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ fn162 h (elimEqGt11 c₀ arg71 a a' μ μ'))) ⊔
        fn86 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ fn162 0 fun _ => (c₀, arg71)) := by
  rw [fromCols_tensor_one_matrix]
  refine le118 ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, fn162, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (along_eq_gt_le2 _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (along_eq_gt_le2 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (along_eq_gt_le2 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (along_eq_gt_le2 _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem zero_eq_gt_r₀' (hs : r.Struct55) (hm : FintypeImpTag2 r₁ r₂ r) (hp : ZeroLeImpZeroEq r₁ c₀ r₀ a v) (hp' : ZeroLeImpZeroEq r₂ arg71 r₀' a' v')
    (hu : (r₁.N (fn162 0 fun _ => r₀) (fn162 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (fn162 0 fun _ => r₀') (fn162 0 fun _ => arg71) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.FintypeImpTag3 (a i, u') (c₀, u')) (hb' : ∀ u j, r.FintypeImpTag3 (u, a' j) (u, arg71)) :
    (r.N (fn162 0 fun _ => (r₀, r₀')) (fn162 0 (elimEqGt11 c₀ arg71 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (fn162 0 fun _ => r₀) (fn162 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (fn162 0 fun _ => r₀') (fn162 0 a') v' -
        r₁.N (fn162 0 fun _ => r₀) (fn162 0 a) v * r₂.N (fn162 0 fun _ => r₀') (fn162 0 a') v' := by
  obtain ⟨ρ⟩ := r.nonempty_zeroImp5
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (fn86 q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (fn162 0 fun _ => (r₀, r₀')) t q :=
    fun t q => rel_comp_pow_eq_gt ρ t _ q
  have hD := hm.fn162 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.fn162 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => arg71) 1
  have hB := hm.fn162 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.fn162 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => arg71) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := rel_add_rel_le2 ρ.M.toLatticeSystemRelFintypeSubImp (tensor_comp_eq_gt_one_le_tensor v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (tensor_comp_eq_gt v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← fromCols_tensor_one_matrix, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine le35 (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (fn162 0 fun _ => r₀) (fn162 0 a) v) *
        (Fintype.card μ' - r₂.N (fn162 0 fun _ => r₀') (fn162 0 a') v')) fun c hc => ?_
    have h₁ : fn86 (v ⊗ₖ v') (ρ.U ∘ fn162 c fun i => (a i.1, a' i.2)) ≤
        fn86 (v ⊗ₖ v') (ρ.U ∘ fn162 (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => map_le_map2 _ (ρ.monotone10 ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (tensor_comp_eq_gt_one_le_tensor (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (fromCols_tensor_one_matrix (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := rel_add_rel_le2 ρ.M.toLatticeSystemRelFintypeSubImp h₁ h₂
    have h₄ := (ρ.M.rel_le_rel7 (fromCols_one_tensor_fromCols (c₀ := c₀) (arg71 := arg71) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (rel_add_rel_le2 ρ.M.toLatticeSystemRelFintypeSubImp bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (fn162 0 fun _ : μ => r₀) (Sum.elim (fn162 c a) (fn162 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (fn162 0 fun _ : μ' => r₀') (Sum.elim (fn162 c a') (fn162 0 fun _ : μ' => arg71)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (fn162 0 (fun _ => r₀) k.1).mul (fn162 0 (fun _ => r₀') k.2)) =
        fn162 0 fun _ => (r₀, r₀') := by funext k; simp [fn162, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, eq_exp_mul_zero hs _ _ _ c, eq_exp_mul_zero hs _ _ _ (c + c), eq_exp_mul_zero hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem sub_comp_eq_sub (h : ℝ) (a : ι → C) : Tag.sub6 ∘ fn162 h a = fn162 (-h) a := rfl

theorem zero_eq_zero_transpose (r : FintypeImpTagNamespace C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.aux27.N (fn162 0 b) (fn162 0 a) m = r.N (fn162 0 a) (fn162 0 b) m.transpose := by
  rw [r.eq_sub_comp_sub_comp_transpose, sub_comp_eq_sub, sub_comp_eq_sub, neg_zero]

theorem FintypeImpTag2.aux27 (h : FintypeImpTag2 r₁ r₂ r) : FintypeImpTag2 r₁.aux27 r₂.aux27 r.aux27 := fun b a m b' a' m' => by
  rw [r.eq_sub_comp_sub_comp_transpose, r₁.eq_sub_comp_sub_comp_transpose, r₂.eq_sub_comp_sub_comp_transpose, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.sub6, Tag.mul, add_comm]

theorem ZeroLeImp.aux27 {r : FintypeImpTagNamespace C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : ZeroLeImp r c₀ r₀ b v) :
    ZeroLeImpZeroEq r.aux27 r₀ c₀ b v.transpose := fun c hc => by
  rw [zero_eq_zero_transpose, r.eq_sub_comp_sub_comp_transpose, Sum.comp_elim, sub_comp_eq_sub, sub_comp_eq_sub, sub_comp_eq_sub, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem fintypeImp17 {r : FintypeImpTagNamespace C R} {τ t₀ : R} (h : r.FintypeImpTag4 τ t₀) : r.aux27.FintypeImpTag3 τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.sub6 ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.sub6 ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.eq_sub_comp_sub_comp_transpose, r.eq_sub_comp_sub_comp_transpose, e, e]
  exact h _ _ _ _

theorem zero_elimEq_zero_eq {c₀ : C} {r₀ : R} {arg71 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.Struct55) (hm : FintypeImpTag2 r₁ r₂ r) (hp : ZeroLeImp r₁ c₀ r₀ b p)
    (hp' : ZeroLeImp r₂ arg71 r₀' b' p')
    (hu : (r₁.N (fn162 0 fun _ => r₀) (fn162 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (fn162 0 fun _ => r₀') (fn162 0 fun _ => arg71) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.FintypeImpTag4 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.FintypeImpTag4 (τ, b' k) (τ, r₀')) :
    (r.N (fn162 0 (elimEqGt11 r₀ r₀' b b' μ μ')) (fn162 0 fun _ => (c₀, arg71))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (fn162 0 b) (fn162 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (fn162 0 b') (fn162 0 fun _ => arg71) p' -
        r₁.N (fn162 0 b) (fn162 0 fun _ => c₀) p * r₂.N (fn162 0 b') (fn162 0 fun _ => arg71) p' := by
  have h := zero_eq_gt_r₀' hs.aux27 hm.aux27 hp.aux27 hp'.aux27 (by rw [zero_eq_zero_transpose, Matrix.transpose_one, hu])
    (by rw [zero_eq_zero_transpose, Matrix.transpose_one, hu']) (fun k τ' => fintypeImp17 (hb k τ')) fun τ k => fintypeImp17 (hb' τ k)
  simpa only [zero_eq_zero_transpose, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end CoreLib.Networks.NSAux4

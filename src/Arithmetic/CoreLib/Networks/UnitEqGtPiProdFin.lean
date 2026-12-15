module

public import Arithmetic.CoreLib.Networks.EqExpDiv

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAddOneMul2

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem unit_eq_gt_le (b : R) (a : μ ⊕ ι → C) :
    r.fn47 (fun _ : Unit => b) a ≤ r.fn47 (fun _ : Unit => b) (a ∘ .inl) + r.fn47 (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem unit_eq_gt_add (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.fn47 (fun _ : Unit => b) a + ∑ m, r.one_one b (a (e m)) ≤
      r.fn47 (fun _ : Unit => b) (a ∘ e) + ∑ i, r.one_one b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.fn47 (fun _ : Unit => b) (a ∘ E) = r.fn47 (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.aux2 (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := unit_eq_gt_le r b (a ∘ E)
  have h3 := r.le_sum_oneOne (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.one_one b (a i) = ∑ m, r.one_one b (a (e m)) + ∑ i, r.one_one b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold FintypeImpMatrix.fn47 at h2 ⊢
  linarith
end rank

theorem oneOne_eq_exp_mul {C R : Type} {r : FintypeImpTagNamespace C R} (hr : r.Struct55) (b : Tag R) (c : C) (h : ℝ) :
    r.one_one b ⟨c, h⟩ = Real.exp h * r.one_one b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, FintypeImpMatrix.one_one] using key

def unitEqGtPiProdFin {A : Type} [Fintype A] (l : ℝ) (c : LabelledNetwork A) (n : ℕ) : Network :=
  eqGt20 l (fun _ : Unit => LabelledNetwork.piProd fun _ : Fin (n + 1) => LabelledNetwork.eqEq8 A)
    (fun i : Fin (n + 1) => LabelledNetwork.piProd fun p => if p = i then LabelledNetwork.eqEq8 A else c) fun _ _ => 1

def unitEqGt {A : Type} [Fintype A] (l : ℝ) (c : LabelledNetwork A) (β : ℝ) : Network :=
  eqGt20 l (fun _ : Unit => LabelledNetwork.eqEq8 A) (fun o : Bool => if o then c.up β else LabelledNetwork.eqEq8 A) fun _ _ => 1

def fn142 {A P : Type} [Fintype A] [Fintype P] (c : LabelledNetwork A) (f : P → Bool) : LabelledNetwork (P → A) :=
  LabelledNetwork.piProd fun p => if f p then c else LabelledNetwork.eqEq8 A

theorem mul_sum_zero_eq {A P : Type} [Fintype A] [Fintype P] (c : LabelledNetwork A) (f : P → Bool) (l β : ℝ) :
    (fn142 c f).up (l * ∑ p, if f p then β else 0) =
      LabelledNetwork.piProd fun p => if f p then c.up (l * β) else LabelledNetwork.eqEq8 A := by
  rw [fn142, mul_sum, ← piProd_eq_gt_eq_piProd_sum]
  congr 1
  funext p
  cases f p <;> simp [zero_eq13]

theorem field_le_card_mul {A P : Type} [Fintype A] [Fintype P] (c : LabelledNetwork A) (f : P → Bool) :
    (fn142 c f).field23 ≤ Fintype.card P * c.field23 := by
  refine (LabelledNetwork.piProd_field_le_sum _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [eqEq_field_eq_zero] using c.zero_le_field2
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, LabelledNetwork (𝒜 σ)}

theorem tendsto_eq_gt_paired_piProd_eq_gt {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (paired l (LabelledNetwork.eqEq8 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (paired l (LabelledNetwork.piProd fun _ : ι => LabelledNetwork.eqEq8 (𝒜 σ)) (fn142 (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [fn142, paired_piProd_eq_prod_paired]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (paired_eqEq_eq_one F hl.le l).symm)
  · exact hP

theorem tendsto_eq_gt_unitEq (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).field23) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (paired l (LabelledNetwork.eqEq8 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (unitEqGt l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (unitEqGtPiProdFin l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have x2 := tendsto_eq_gt_paired_piProd_eq_gt F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := fintypeImp_and_struct2 F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => fn142 (c σ) f)
    (fun (_ : Unit) σ => LabelledNetwork.piProd fun _ : Fin (n + 1) => LabelledNetwork.eqEq8 (𝒜 σ))
    (fun f => squeeze_zero (fun _ => LabelledNetwork.zero_le_field2 _) (fun σ => field_le_card_mul _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => LabelledNetwork.zero_le_field2 _) (fun σ => LabelledNetwork.piProd_field_le_sum _) (by simp [eqEq_field_eq_zero]))
    fun f _ => ⟨_, (x2 f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have h6 (f) : r.one_one ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [oneOne_eq_exp_mul hshift, tendsto_nhds_unique (hr.one_one F f ()) (x2 f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have x3 : ∑ f, r.one_one ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [h6]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.one_one ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.one_one ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [h6, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have h8 : T ^ (n + 1) ≤ r.fn47 (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := eqGt_unit_eq_gt_eq_gt_one F (P := Fin (n + 1)) l hl (LabelledNetwork.eqEq8 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else LabelledNetwork.eqEq8 _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, zero_eq13, a, mul_sum_zero_eq, unitEqGt] using h
  refine ⟨r.fn47 (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [zero_eq13, unitEqGtPiProdFin, fn142, e]
  · have h9 : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := unit_eq_gt_add r ⟨(), 0⟩ a he
    rw [x3, hsome, h9] at split
    rw [Real.exp_nat_mul] at hcol
    unfold FintypeImpMatrix.fn47 at split h8 ⊢
    linarith

theorem add_one_mul_pow_mul_sub_mul {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have h6 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one h6).2 hn
  have h8 : u * Q = n + 1 := div_mul_cancel₀ _ h6.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) h6.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← h8]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have h9 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end CoreLib.Networks.NSAddOneMul2

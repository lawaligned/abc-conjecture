module

public import Arithmetic.CoreLib.Networks.AbsFintypeImp
public import Arithmetic.CoreLib.Networks.IsGLBAndGtZeroGeZeroExists

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSRelEqRel
open LatticeSystem LatticeSystem.Sub ZeroImpSubUnitImp
variable {C R : Type} {r r' : FintypeImpTagNamespace C R} (ρ : ZeroImpSubUnitImp r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le76 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_le_low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem option_eq_gt_elim2 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (le76 ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => le76 ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (le76 ρ a i)]

theorem low_option_eq_gt_elim_eq_low (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (low_le_low_le ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => low_le_low_le ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (low_le_low_le ρ b k)]

theorem unit_eq_gt_eq (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_unit_eq_gt_eq (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem le_low {u u₀ : C} (h : r.FintypeImpTag3 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← rel_low_eq ρ, ← rel_low_eq ρ, option_eq_gt_elim2, option_eq_gt_elim2, unit_eq_gt_eq, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← unit_eq_gt_eq, rel_low_eq]; exact ENNReal.coe_ne_top
  rw [← ρ.M.rel_eq_rel8, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.rel_eq_rel8, ρ.M.rel_eq_rel8] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem le180 {τ t₀ : R} (h : r.FintypeImpTag4 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← rel_low_eq ρ, ← rel_low_eq ρ, low_option_eq_gt_elim_eq_low, low_option_eq_gt_elim_eq_low, low_unit_eq_gt_eq, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low_unit_eq_gt_eq, rel_low_eq]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel_eq_rel_add2, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem rel_ne (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.rel_eq_rel8, rel_eq2]; exact ENNReal.coe_ne_top

private theorem aux448 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  isGLB_and_gt_zero_ge_zero_exists ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (rel_ne ρ k₀ _)

theorem isGLB_abs_exists_ge_zero_eq_sub : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.zero3 k₀ γ c b) := by
  have h := (aux448 ρ k₀ γ c b).imp fun _ => And.left
  rw [zero3, dite_eq_left h]
  exact h.choose_spec

theorem zero_le20 {y : ℝ} (hy : 0 ≤ y) : ρ.zero3 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLB_abs_exists_ge_zero_eq_sub ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem le_zero12 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.zero3 k₀ γ c b :=
  (isGLB_abs_exists_ge_zero_eq_sub ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem mem_zero_le_and_rel_inf_eq {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.zero3 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, imp2⟩ := aux448 ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := imp2 ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(isGLB_abs_exists_ge_zero_eq_sub ρ k₀ γ c b).unique hG]
    exact (ρ.M.rel_le_rel7 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem zero_le_zero8 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.zero3 k₀ γ c b ≤ ρ.zero3 k₀ γ c' b' :=
  le_zero12 ρ k₀ γ c' b' fun y hy => (zero_le20 ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monotone10 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem rel_eq_ofReal_exp_sub_one_mul (h : r.Struct55) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.one_one k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.monotone10 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.rel_eq_rel8, ρ.M.rel_eq_rel8, rel_eq2, rel_eq2] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.one_one k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, FintypeImpMatrix.one_one,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem isGLB_abs_exists_lt_eq_zero (h : r.Struct55) : IsGLB {A | ∃ b' < b, A = ρ.zero3 k₀ γ c b'} (ρ.zero3 k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ zero_le_zero8 ρ k₀ γ le_rfl hb.le, fun G hG => le_zero12 ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one_one k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one_one k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← rel_eq_ofReal_exp_sub_one_mul ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.rel_le_rel7 ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((zero_le20 ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : ZeroImpSubUnitImp r')

theorem struct_unit_eq_gt (x : Tag C) :
    Struct58 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := Struct58.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [eq_gt_one_eq_sup, eqGt_eq_top2, pow_unit_eq2, low_unit_eq_gt_eq] using h

theorem struct_unit_eq_gt_unit_inf_eq {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : Struct58 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using struct_unit_eq_gt ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (struct_unit_eq_gt ρ k₀ ρ' (x y)).inf ih

private theorem tendsto_eq_gt_rel_inf_eq_gt {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.zero3 k₀ γ c b) ≤ ε n)
    (h6 : ∀ n, Y n ⊆ Z n) (eqGt5 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.zero3 k₀ γ c b) +
      ρ.M.rel (ρ.zero3 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel2 (Finset.le_inf fun y hy => zero_le20 ρ k₀ γ c b (eqGt5 n y hy)), add_zero]
  exact (ρ.M.rel_le_rel7 (inf_mono (h6 n)) _).trans (hY n)

theorem struct_unit_eq_gt_unit_zero : Struct58 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.zero3 k₀ γ c b) (ρ'.zero3 k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY imp2 using fun n => mem_zero_le_and_rel_inf_eq ρ k₀ γ c b (pos n)
  choose Y' hY' distFrobIterInv using fun n => mem_zero_le_and_rel_inf_eq ρ' k₀ γ c b (pos n)
  have eqGt5 : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => struct_unit_eq_gt_unit_inf_eq ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendsto_eq_gt_rel_inf_eq_gt ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero imp2
      (fun _ => subset_union_left.trans (subset_insert _ _)) eqGt5)
    (tendsto_eq_gt_rel_inf_eq_gt ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero distFrobIterInv
      (fun _ => subset_union_right.trans (subset_insert _ _)) eqGt5)
end cut

end CoreLib.Networks.NSRelEqRel

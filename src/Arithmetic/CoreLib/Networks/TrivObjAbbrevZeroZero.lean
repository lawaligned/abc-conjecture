module

public import Arithmetic.CoreLib.Networks.TameAnd
public import Arithmetic.CoreLib.Networks.StructUnitEqGt
public import Arithmetic.CoreLib.Networks.BotLeLeMono

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSBotLeLe
open LatticeSystem LatticeSystem.Sub

variable {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} {I : Finset BitIdx} {A : VarPathBitIdxImp r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem aux_zero_eq_trivObj (x : VarPath BitIdx) : aux48 x 0 = VarPath.trivObj := ite_eq_left le_rfl

theorem aux47 (h : MoveFintypeImp r) (A : VarPathBitIdxImp r I) {x : VarPath BitIdx} (hx : field45 I x) :
    field4 A.r (fun (_ : Bool) y => A.pc (aux48 x y)) (fun _ y => A.pr (aux48 x y))
      fun _ _ => VarPath.innerOn I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.tameAnd4
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨aux48 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aux48 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.aux48 _) fun _ => hx.aux48 _).trans (hN b a m)⟩

abbrev fn272 (ρ : ZeroImpSubUnitImp A.r) : ρ.Sub Unit := ρ.K ⟨A.pr VarPath.trivObj, 0⟩
abbrev trivObjAbbrevZeroZero (ρ : ZeroImpSubUnitImp A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc VarPath.trivObj, c⟩
abbrev zeroZeroEq (ρ : ZeroImpSubUnitImp A.r) (x : VarPath BitIdx) (c b : ℝ) : ρ.Sub Unit :=
  ρ.zero3 ⟨A.pr VarPath.trivObj, 0⟩ (fun y => A.pc (aux48 x y)) c b
def EqTrivObjOr (A : VarPathBitIdxImp r I) (u : A.C) : Prop :=
  u = A.pc VarPath.trivObj ∨ ∃ x b, field45 I x ∧ 0 < field41 I x ∧ u = A.field146 x b

section cut
variable {C R : Type} {r : FintypeImpTagNamespace C R} (ρ : ZeroImpSubUnitImp r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem le_zero12 : ρ.K k₀ ≤ ρ.zero3 k₀ γ c b :=
  (ρ.isGLB_abs_exists_ge_zero_eq_sub k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem zero_le20 {y : ℝ} (hy : 0 ≤ y) : ρ.zero3 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_abs_exists_ge_zero_eq_sub k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem zero_le_zero3 : ρ.zero3 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using zero_le20 ρ k₀ γ c b le_rfl
end cut

theorem gaussianReal_zero_eq_zero_gaussianReal_zero (b : ℝ) : gaussianRealZeroOne2 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gaussianRealZeroOne2]
  split_ifs with hb <;> simp [hb]

variable (ρ : ZeroImpSubUnitImp A.r)

theorem zeroZero_le_trivObj (x : VarPath BitIdx) (c b : ℝ) : zeroZeroEq ρ x c b ≤ trivObjAbbrevZeroZero ρ c ⊔ fn272 ρ := by
  simpa only [aux_zero_eq_trivObj] using zero_le_zero3 ρ ⟨A.pr VarPath.trivObj, 0⟩ (fun y => A.pc (aux48 x y)) c b

theorem exists_eqTriv_and_zeroZero (h : MoveFintypeImp r) {x : VarPath BitIdx} (hx : field45 I x) (b : ℝ) :
    (∃ u, EqTrivObjOr A u ∧ ∀ c, zeroZeroEq ρ x c b = ρ.U ⟨u, c⟩ ⊔ fn272 ρ) ∨ ∀ c, zeroZeroEq ρ x c b = fn272 ρ := by
  have hc : ∀ _ : Bool, A.pc (aux48 x 0) = A.pc VarPath.trivObj := fun _ => by rw [aux_zero_eq_trivObj]
  have hr : ∀ _ : Bool, A.pr (aux48 x 0) = A.pr VarPath.trivObj := fun _ => by rw [aux_zero_eq_trivObj]
  rcases (zero_le_innerOn I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (zeroZeroEq ρ x c b) (fn272 ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(aux47 h A hx).rel_zero_eq_ofReal_exp_mul_gaussianReal hc hr ρ true c b, ← h₀, Real.sqrt_zero, gaussianReal_zero_eq_zero_gaussianReal_zero]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (zeroZero_le_trivObj ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (le_zero12 ρ _ _ c b) (zeroZero_le_trivObj ρ x c b)
      have one := (aux47 h A hx).oneOne_eq2 hc hr true le_rfl c 0
      rw [aux_zero_eq_trivObj] at one
      rw [ρ.M.rel_eq_rel8, ρ.rel_eq2, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (le_zero12 ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < field41 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((aux47 h A hx).zero_eq_zero9 hc hr ρ A.struct true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem pow_along (h : MoveFintypeImp r) {x : VarPath BitIdx} (hx : field45 I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, EqTrivObjOr A u ∧
    ∀ c, along v (zeroZeroEq ρ x c b) ⊔ pow σ (fn272 ρ) = along w (ρ.U ⟨u, c⟩) ⊔ pow σ (fn272 ρ) := by
  rcases exists_eqTriv_and_zeroZero ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, along_eq_along, sup_assoc, sup_eq_right.2 (along_le_pow _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, along_eq_gt_zero, bot_sup_eq, sup_eq_right.2 (along_le_pow _ _)]

theorem rel_comp_pow_eq_gt {C R : Type} [Preorder C] [Preorder R] {r : FintypeImpMatrix C R} (ρ : ZeroImpSubUnitImp r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (fn86 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.rel_eq_rel8, ← eqGt_one_matrix_eq_gt_eq_pow]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def eqEq8 (ρ : ZeroImpSubUnitImp A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (trivObjAbbrevZeroZero ρ c ⊔ fn272 ρ)

def compEqGt (ρ : ZeroImpSubUnitImp A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  fn86 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (fn272 ρ)

section compEqGt
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem rel_compEq_pow_eq (c : ℝ) : ρ.M.rel (compEqGt ρ u w c) (pow σ (fn272 ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr VarPath.trivObj, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [compEqGt, rel_comp_pow_eq_gt, ← A.struct.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem rel_compEq_eqEq_pow (hu : ∀ i, EqTrivObjOr A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (compEqGt ρ u w c ⊔ eqEq8 ρ σ c') (pow σ (fn272 ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr VarPath.trivObj, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : compEqGt ρ u w c ⊔ eqEq8 ρ σ c' = fn86 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc VarPath.trivObj, c'⟩) ⊔ pow σ (fn272 ρ) := by
    rw [compEqGt, eqEq8, pow_eq_pow2, Sum.comp_elim, fromCols_elim_eq, ← sup_sup_distrib_right, ← one_matrix_eq_eq (trivObjAbbrevZeroZero ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc VarPath.trivObj, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc VarPath.trivObj, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, rel_comp_pow_eq_gt, ← ENNReal.ofReal_coe_nnreal, tags, A.struct.col, A.aux52 u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end compEqGt

variable (v : Matrix σ ι ℚ) (x : ι → VarPath BitIdx) (β₀ : ι → ℝ)

def eqGt8 (β c : ℝ) : ρ.Sub σ := (fn86 v fun i => zeroZeroEq ρ (x i) c (β - β₀ i)) ⊔ pow σ (fn272 ρ)

def relEqGtZero (β : ℝ) : ℝ := (ρ.M.rel (eqGt8 ρ v x β₀ β 0) (pow σ (fn272 ρ))).toReal

omit [DecidableEq σ] in
theorem le_le2 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : eqGt8 ρ v x β₀ β c ≤ eqGt8 ρ v x β₀ β' c' :=
  sup_le_sup_right (le164 _ fun _ => ρ.zero_le_zero8 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem le_le3 (β c : ℝ) : eqGt8 ρ v x β₀ β c ≤ eqEq8 ρ σ c :=
  sup_le (le_pow21 _ fun _ => zeroZero_le_trivObj ρ _ _ _) (pow_le_pow6 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem eqTriv_and_eqGt_eq (h : MoveFintypeImp r) (hx : ∀ i, field45 I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, EqTrivObjOr A (u i)) ∧ ∀ c, eqGt8 ρ v x β₀ β c = compEqGt ρ u w c := by
  choose u w hu e using fun i => pow_along ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => eq162 fun i => e i c⟩

theorem botLe_pow_eqGt_eqEq (h : MoveFintypeImp r) (hx : ∀ i, field45 I (x i)) :
    Bot_leLeMono (pow σ (fn272 ρ)) (eqGt8 ρ v x β₀) (eqEq8 ρ σ) (relEqGtZero ρ v x β₀) := by
  choose u w hu e using eqTriv_and_eqGt_eq ρ v β₀ h hx
  have len : ∀ β, relEqGtZero ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr VarPath.trivObj, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [relEqGtZero, e, rel_compEq_pow_eq, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (eqGt8 ρ v x β₀ β c) (pow σ (fn272 ρ)) =
      ENNReal.ofReal (Real.exp c * relEqGtZero ρ v x β₀ β) := fun β c => by rw [len, e, rel_compEq_pow_eq]
  refine ⟨fun _ _ => le_sup_right, le_le2 ρ v x β₀, fun c c' hc => ?_, le_le3 ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact pow_le_pow6 (sup_le_sup_right (ρ.monotone10 (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.rel_le_rel7 (le_le2 ρ v x β₀ hβ le_rfl) _)
  · have low := rel_compEq_eqEq_pow ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (le_le3 ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := rel_compEq_eqEq_pow ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := eqEq8 ρ σ c') (pow_le_pow6 le_sup_right) le_sup_right, ρ.M.rel_eq_rel8, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def fn113 (ρ : ZeroImpSubUnitImp A.r) (v : Matrix σ ι ℚ) (x : ι → VarPath BitIdx) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  fn86 v (ρ.U ∘ fun i => ⟨A.pc (aux48 (x i) a), a * β₀ i⟩) ⊔ pow σ (fn272 ρ)

omit [DecidableEq σ] in
theorem eqGt_mul_le {a : ℝ} (ha : 0 < a) (β : ℝ) : eqGt8 ρ v x β₀ β (a * β) ≤ fn113 ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (along_along _ (zero_le20 ρ _ _ _ _ ha.le)).trans ((along_le_along_pow _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact along_eq_gt_le2 v (ρ.U ∘ fun i => ⟨A.pc (aux48 (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem rel_sup_eq_gt_eqGt_mul_pow (h : MoveFintypeImp r) (hx : ∀ i, field45 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (fn113 ρ v x β₀ a)
      ((B.sup fun β => eqGt8 ρ v x β₀ β (a * β)) ⊔ pow σ (fn272 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (aux47 h A (hx i)).rel_sup_eq_gt_zero_add_mul (fun _ => by rw [aux_zero_eq_trivObj]) (fun _ => by rw [aux_zero_eq_trivObj])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [fn113]
  refine (rel_le_rel_add_rel5 _ _ _ _).trans ?_
  rw [ρ.M.rel2 le_sup_right, add_zero]
  refine (rel_le_sum_rel2 _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (along_le_along_pow _ _ _).trans (sup_le_sup_right (map_le_iff_le.2 (Finset.sup_le fun b hb => ?_)) _)
  refine map_le_iff_le.1 (le_trans ?_ (le_sup (f := fun β => eqGt8 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (along_eq_gt_le2 v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem eq350 (h : MoveFintypeImp r) (hx : ∀ i, field45 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * relEqGtZero ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr VarPath.trivObj, 0⟩) (fun i => ⟨A.pc (aux48 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * relEqGtZero ρ v x β₀ β :=
  (botLe_pow_eqGt_eqEq ρ v β₀ h hx).integrable_eq_gt_mul_exp_mul_and ha (eqGt_mul_le ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((rel_comp_pow_eq_gt ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => rel_sup_eq_gt_eqGt_mul_pow ρ v β₀ h hx ha

end CoreLib.Networks.NSBotLeLe

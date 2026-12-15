module

public import Arithmetic.CoreLib.Networks.NonemptyZeroImp3
public import Arithmetic.CoreLib.Networks.RelEqRel
public import Arithmetic.CoreLib.Networks.AppEqAppUnit
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRelAdd
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSStruct5
open LatticeSystem LatticeSystem.Sub

section lattice
variable (M : LatticeSystemRelFintypeSubImp.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toLatticeSystem.Sub σ)

def relToRealVariable (X : M.toLatticeSystem.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toLatticeSystem.Sub σ}

theorem relTo_le_relTo (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : relToRealVariable M K X ≤ relToRealVariable M K Y :=
  ENNReal.toReal_mono hY (M.rel_le_rel7 h K)

theorem relTo_eq_relTo_add (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    relToRealVariable M K (X ⊓ Y) = relToRealVariable M K X + relToRealVariable M K Y - relToRealVariable M K (X ⊔ Y) := by
  have fin {Z : M.toLatticeSystem.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.rel_le_rel7 h K)
  have h := congrArg ENNReal.toReal (M.rel_add_rel_eq_rel_add_rel hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [relToRealVariable]
  linarith

theorem relTo_add_relTo_sub {a b c d : M.toLatticeSystem.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relToRealVariable M K (a ⊓ c) + relToRealVariable M K (b ⊓ d) - relToRealVariable M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ relToRealVariable M K (a ⊓ d) := by
  have fin {Z : M.toLatticeSystem.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.rel_le_rel7 (h.trans le_sup_left) K)
  have modular := relTo_eq_relTo_add (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : relToRealVariable M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ relToRealVariable M K (a ⊓ d) :=
    relTo_le_relTo (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : relToRealVariable M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ relToRealVariable M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    relTo_le_relTo (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section fn86
variable {M : LatticeSystem.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem along_eq_gt_le2 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : along (fun m => q m i) (U i) ≤ fn86 q U :=
  le_sup (f := fun i => along (fun m => q m i) (U i)) (mem_univ i)

theorem along_le_pow (v : σ → ℚ) (U : M.Sub Unit) : along v U ≤ pow σ U := by
  simpa only [pow_unit_eq2, along] using pow_map_le_pow (Matrix.of fun i (_ : Unit) => v i) U

theorem eqGt_one_matrix_eq_gt_eq_pow [DecidableEq σ] (K : M.Sub Unit) : eqGt15 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [pow_eq_eq, eqGt15]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [selMat, Matrix.one_apply, eq_comm]

theorem one_matrix_eq_eq [DecidableEq σ] (U : M.Sub Unit) : fn86 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (NSColNeZero.one_matrix_eq_eq _).trans (eqGt_one_matrix_eq_gt_eq_pow U)
end fn86

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : FintypeImpMatrix C R} (ρ : ZeroImpSubUnitImp r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def fn46 (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := fn86 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem le176 (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ fn46 ρ k a v := le_sup_right

theorem along_eq_gt_le (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : along (fun m => v m i) (ρ.U (a i)) ≤ fn46 ρ k a v :=
  (along_eq_gt_le2 v (ρ.U ∘ a) i).trans le_sup_left

theorem le150 {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, along (fun m => v m i) (ρ.U (a i)) ≤ T) : fn46 ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem rel_pow_eq_gt (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (fn46 ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [fn46, ρ.M.rel_eq_rel8, ← eqGt_one_matrix_eq_gt_eq_pow]
  exact h

theorem rel_pow_ne (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (fn46 ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel_pow_eq_gt]
  exact ENNReal.coe_ne_top

theorem relTo_tow924590_pow_eq (a : ι → C) (v : Matrix σ ι ℚ) :
    relToRealVariable ρ.M.toLatticeSystemRelFintypeSubImp (pow σ (ρ.K k)) (fn46 ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (rel_pow_eq_gt ρ k a v)

theorem fromCols_eq (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    fn46 ρ k (Sum.elim a a') (Matrix.fromCols v v') = fn46 ρ k a v ⊔ fn46 ρ k a' v' := by
  rw [fn46, Sum.comp_elim, NSColNeZero.fromCols_elim_eq, sup_sup_distrib_right]
  rfl

theorem relTo_tow924590_pow_eq_gt_add_eq (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    relToRealVariable ρ.M.toLatticeSystemRelFintypeSubImp (pow σ (ρ.K k)) (fn46 ρ k a v ⊓ fn46 ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := rel_pow_ne ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [fromCols_eq] at hT
  rw [relTo_eq_relTo_add hT (le176 ..) (le176 ..) le_sup_left le_sup_right, ← fromCols_eq, relTo_tow924590_pow_eq, relTo_tow924590_pow_eq,
    relTo_tow924590_pow_eq]

theorem eq_gt_one_eq_pow [DecidableEq σ] (c : C) : fn46 ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [pow_eq_pow2, ← one_matrix_eq_eq (ρ.U c)]
  rfl
end span

theorem eq_gt_eq_gt_one_eq_card {C R : Type} [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.one_one k c := by
  obtain ⟨ρ⟩ := r.nonempty_zeroImp5
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← relTo_tow924590_pow_eq ρ, eq_gt_one_eq_pow, relToRealVariable, ρ.M.rel_pow_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [FintypeImpMatrix.one_one, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section oneMulKroneckerMap
variable {C C' R : Type} {r : FintypeImpTagNamespace (C × C') R} (ρ : ZeroImpSubUnitImp r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def oneMulKroneckerMap (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  fn46 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem pow_le_oneMul (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ oneMulKroneckerMap ρ k a v a' v' := le_sup_right

theorem along_eq_gt_one (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    along (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ oneMulKroneckerMap ρ k a v a' v' :=
  along_eq_gt_le ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem oneMul_eq_oneMul_elim (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    oneMulKroneckerMap ρ k a v a' v' ⊔ oneMulKroneckerMap ρ k b w a' v' = oneMulKroneckerMap ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (le150 ρ k (le176 ..) fun i => ?_) (le150 ρ k (le176 ..) fun i => ?_))
    (le150 ρ k (le_sup_of_le_left (le176 ..)) ?_)
  · exact along_eq_gt_one ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact along_eq_gt_one ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (along_eq_gt_one ρ k a v a' v' i j)
    · exact le_sup_of_le_right (along_eq_gt_one ρ k b w a' v' i j)

theorem oneMul_eq_oneMul_elim_fromCols (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    oneMulKroneckerMap ρ k a v a' v' ⊔ oneMulKroneckerMap ρ k a v b' w' = oneMulKroneckerMap ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (le150 ρ k (le176 ..) fun i => ?_) (le150 ρ k (le176 ..) fun i => ?_))
    (le150 ρ k (le_sup_of_le_left (le176 ..)) ?_)
  · exact along_eq_gt_one ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact along_eq_gt_one ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (along_eq_gt_one ρ k a v a' v' i j)
    · exact le_sup_of_le_right (along_eq_gt_one ρ k a v b' w' i j)
end oneMulKroneckerMap

theorem eq_gt_elim_eq {C R : Type} (r : FintypeImpTagNamespace C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.FintypeImpTag3 c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_zeroImp5
  have high : fn46 ρ k (fun i => ⟨a i, 0⟩) v ≤ fn46 ρ k (fun i => ⟨a i, c⟩) v :=
    le150 ρ k (le176 ..) fun i =>
      (along_along _ (ρ.monotone10 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (along_eq_gt_le ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : fn46 ρ k (fun i => ⟨a i, 0⟩) v ≤ fn46 ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine le150 ρ k (le176 ..) fun i => (along_le_pow ..).trans ?_
    rw [eq_gt_one_eq_pow]
    simpa [ZeroImpSubUnitImp.low] using pow_le_pow6 (ι := σ) (ρ.le_low (hc (a i)) 0 fun _ : Unit => k)
  have meet := relTo_le_relTo (le_inf high plain)
    (ne_top_of_le_ne_top (rel_pow_ne ρ k _ v) (ρ.M.rel_le_rel7 inf_le_left _))
  rw [relTo_tow924590_pow_eq_gt_add_eq, relTo_tow924590_pow_eq] at meet
  linarith

end CoreLib.Networks.NSStruct5

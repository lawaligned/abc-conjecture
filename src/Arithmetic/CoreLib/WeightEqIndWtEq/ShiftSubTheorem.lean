module

public import Arithmetic.CoreLib.SubUnitFintype.ShiftSubOne
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.WeightEqIndWtEq
open LatticeSystem LatticeSystem.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : LatticeSystem.{u} R}

theorem pow_eq_sup_eq_gt_map_eqOne (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (eqOneZeroTheoremCommRing R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => mem_pullback_eqOne_one.2 (mem_one_iff_eq_gt_mem.1 hx j))
    (inf_eq_gt_pullback _ _ (sum_eqOne_unit_eq R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (eqOneZeroTheoremCommRing R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [pow_unit_eq2] using pow_map_le_pow (eqOneZeroTheoremCommRing R fun _ : Unit => j).transpose U

theorem oplus_eq_map_fromRows [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.oplus B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← oplus_map_fromCols_eq, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one_matrix_eq]

theorem fromCols_eq (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    fn46 (Matrix.fromCols v v') U = fn46 v (fun i => U (.inl i)) ⊔ fn46 v' fun i => U (.inr i) := by
  classical
  simp only [fn46, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem aux247 (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (fn46 v fun i => U i ⊔ V i) = fn46 v U ⊔ fn46 v V := by
  simp only [fn46, along, Sub.map3]
  exact Finset.sup_sup

theorem along_le_pow (v : ι → R) (U : M.Sub Unit) : U.along v ≤ U.pow ι := by
  have h := pow_map_le_pow (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit_eq2] at h

omit [Fintype ι] in
theorem existsEq_iff_exists_matrix2 [DecidableEq ι] {v : Matrix ι κ R} : ExistsEq v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem existsEq_fromCols_one_matrix2 [DecidableEq ι] (t : Matrix ι κ R) : ExistsEq (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  existsEq_iff_exists_matrix2.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : SubUnitFintype.{u} R}

theorem rel_ne6 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.rel_le_rel_add_rel _ _ _)

theorem rel_toReal_eq_rel (A B : N.L ι) : (N.rel A.1 B.1).toReal = ModularVal.rel A B := by
  let O : N.L ι := ⟨_, N.mem_unit ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.fintypeSubRelEqRel C.1, ← N.fintypeSubRelEqRel A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.fintypeSubRelEqRel O.1 C.1, ← N.fintypeSubRelEqRel O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (rel_ne6 _ _) (rel_ne6 _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (rel_ne6 _ _) (rel_ne6 _ _)] at h₁'
  rw [← N.fintypeSubRelEqRel]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem ofReal_spread_eq_rel (A B : N.L ι) : ENNReal.ofReal (ModularVal.spread A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [ModularVal.spread_eq_rel_add, ← rel_toReal_eq_rel, ← rel_toReal_eq_rel, ← ENNReal.toReal_add (rel_ne6 _ _) (rel_ne6 _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨rel_ne6 _ _, rel_ne6 _ _⟩)]

theorem aux363 (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := ModularVal.aux363 a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (ofReal_spread_eq_rel (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [ofReal_spread_eq_rel, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem and_eq3 {a : ℕ → N.toLatticeSystem.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (rel_ne6 ⟨_, ha 0⟩ c) (iSup_le fun n => N.rel_le_rel3 _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem shift_zero_eq (A : N.L ι) : N.shift 0 ι A = A := ShiftLattice.shift_zero_eq A

def shiftSubTheorem (N : SubUnitFintype.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.mem_unit ι⟩

@[simp] theorem shiftSub_one_eq_shiftSub (φ : ℝ) : (shiftSubTheorem N φ ι).1 = N.shiftSubOne φ ι := rfl

theorem shiftSub_mem (φ : ℝ) : N.shiftSubOne φ ι ∈ N.L ι := (shiftSubTheorem N φ ι).2

theorem shiftSub_zero_eq_pow : N.shiftSubOne 0 ι = N.o.pow ι := by rw [SubUnitFintype.shiftSubOne, neg_zero, shift_zero_eq]

theorem shift_shiftSub_eq_shiftSub (s φ : ℝ) : N.shift s ι (shiftSubTheorem N φ ι) = shiftSubTheorem N (φ - s) ι := by
  rw [shiftSubTheorem, shiftSubTheorem, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem antitone_eq_gt_shiftSub : Antitone fun φ => N.shiftSubOne φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.mem_unit ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.mem_unit ι⟩ from
    (N.fintypeZeroLe (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem shiftSub_map_le_shiftSub (t : Matrix κ ι R) (φ : ℝ) : (N.shiftSubOne φ ι).map t ≤ N.shiftSubOne φ κ := by
  have h := N.fintypeMatrix4 (-φ) t ⟨_, N.mem_unit ι⟩ ⟨_, N.mem_unit κ⟩
  simp only [sup_eq_right.2 (pow_map_le_pow t N.o)] at h
  exact le_sup_left.trans h.ge

theorem shiftSub_unit_pow_eq (φ : ℝ) : (N.shiftSubOne φ Unit).pow ι = N.shiftSubOne φ ι := by
  refine le_antisymm ?_ fun x hx => mem_one_iff_eq_gt_mem.2 fun j => ?_
  · rw [pow_eq_sup_eq_gt_map_eqOne]
    exact Finset.sup_le fun j _ => shiftSub_map_le_shiftSub _ φ
  · exact mem_pullback_eqOne_one.1 (map_le_iff_le_pullback.1 (shiftSub_map_le_shiftSub (eqOneZeroTheoremCommRing R fun _ : Unit => j) φ) hx)

theorem shift_shiftSub_one_eq (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftSubTheorem N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shiftSubOne (φ - s) ι := by
  rw [OrderIso.map_sup, shift_shiftSub_eq_shiftSub]
  rfl

end CoreLib.WeightEqIndWtEq

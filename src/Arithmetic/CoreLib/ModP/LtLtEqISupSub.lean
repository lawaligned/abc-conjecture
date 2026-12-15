module

public import Arithmetic.CoreLib.ModP.ISupGeDef

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSAntiAntitoneMap
variable {K : Type} [Field K] {M : FinSystem.{0} K} (G : ImpIdemMulEqNe M) {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem eq336 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.eq220 fun a => G.eq309 (h a)

theorem mul_eq_sum_mem (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (eq_zero102 G.tendsto_finset_eq_gt ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (FinSystem.mul_le_and_mul_le _ _).1.trans (FinSystem.mul_le_and_mul_le _ _).2

theorem mul_eq_mul10 (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [mul_eq_sum_mem G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem mul_eq_zero12 (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := mul_eq_sum_mem G ∅ fun d _ => h d

theorem mul_eq_zero14 {s : Set ℤ} (h : mapEndTopDef f ≤ mapEndTopDef (G.prOf s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (mapEnd_le_mapEnd_iff (G.prOf_mul_prOf_eq_prOf s)).1 h, ← mul_assoc, ImpIdemMulEqNe.prOf, G.mul_aux_eq_smul, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem mul_eq_zero9 {c a : ℤ} (h : mapEndTopDef f ≤ G.ltLt c) (ha : c ≤ a) : G.π a * f = 0 :=
  mul_eq_zero14 G (h.trans (G.ltLt_eq_mapEnd_prOf c).le) (by simpa using ha)

theorem mul_eq_zero8 {c a : ℤ} (h : mapEndTopDef f ≤ G.iSupGeDef c) (ha : a < c) : G.π a * f = 0 :=
  mul_eq_zero14 G (h.trans (G.iSup_eq_mapEnd_prOf c).le) (by simpa using ha)

theorem mul_aux_mul_aux (φ ψ : ℤ → K) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (a b : ℤ) :
    G.π a * (G.aux43 φ * f * G.aux43 ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.aux43 φ * f * G.aux43 ψ) * G.π b = G.π a * G.aux43 φ * f * (G.aux43 ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.mul_aux_eq_smul, G.aux_mul_eq_smul, smul_mul_assoc, smul_mul_smul_comm]

theorem stab_iSup (φ : ℤ → K) (j : ℤ) : Stab (G.aux43 φ) (G.iSupGeDef j) :=
  (G.iSup_mapEnd_eq_iSup_ge_mapEnd_mul _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.aux_mul_eq_smul]
    exact (LatticeSystem.Sub.mapEnd_smul_le_mapEnd _ _ _).trans (G.mapEnd_le_iSup2 hl))

theorem ltLt_eq_iSup_sub (i : ℤ) : G.oneOneSubOne.ltLt i = G.iSupGeDef (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.mapEnd_le_iSup2 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [ImpIdemMulEqNe.oneOneSubOne]))

theorem sub_one_eq (i : ℤ) : G.oneOneSubOne.π (-i - 1) = G.π i := by simp [ImpIdemMulEqNe.oneOneSubOne]

theorem aux_eq_aux_eq_gt_sub_one (φ : ℤ → K) : G.oneOneSubOne.aux43 φ = G.aux43 fun i => φ (-i - 1) := G.eq309 fun i => by
  rw [G.aux_mul_eq_smul, ← sub_one_eq, G.oneOneSubOne.aux_mul_eq_smul]

theorem dimOf_iSup_sub_dimOf_iSup_add_one (i : ℤ) : FinSystem.dimOf (G.iSupGeDef i) - FinSystem.dimOf (G.iSupGeDef (i + 1)) = FinSystem.dimOf (mapEndTopDef (G.π i)) := by
  have := FinSystem.add_eq_add21 (G.idem i) (G.prOf_mul_prOf_eq_prOf (Set.Ici (i + 1)))
    (mul_eq_zero14 G le_rfl (by simp)) (by rw [G.prOf_mul_eq_mem_zero, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.prOf_ici_sub_prOf i)] at this
  rw [G.iSup_eq_mapEnd_prOf, G.iSup_eq_mapEnd_prOf, dimOf_mapEnd_eq, dimOf_mapEnd_eq, dimOf_mapEnd_eq, this, add_sub_cancel_right]

theorem eq_and {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.ltLt i)) :
    ∃ G' : ImpIdemMulEqNe M, (∀ i, G'.iSupGeDef i = P i) ∧ ∀ i, G'.ltLt i = G.ltLt i := by
  have h6 : ∀ i, FinSystem.dimOf (P i) = FinSystem.dimOf (G.iSupGeDef i) := fun i => by
    linarith [FinSystem.dimOf_add_dimOf_eq (c i), FinSystem.dimOf_add_dimOf_eq (G.isCompl5 i)]
  refine ImpIdemMulEqNe.iSup_eq_and_ltLt anti G.monotone_ltLt c ?_ ?_ (by simpa only [h6, dimOf_iSup_sub_dimOf_iSup_add_one] using G.sq)
  · have lim := ValLattice.tendsto_eq_gt_atTop_iSup (a := fun i => G.iSupGeDef (-i)) fun i j h => G.antitone_iSup (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.iSupGeDef, G.iSup_eq_top2] at lim
    exact FinSystem.eq282 le_top
      (le_of_tendsto' lim fun i => (h6 (-i)).ge.trans (FinSystem.dimOf_le_dimOf2 (le_iSup P (-i))))
  · have lim := ValLattice.tendsto_eq_gt_atTop_iInf G.antitone_iSup
    rw [G.iInf_iSup_eq_bot, ValLattice.val_bot] at lim
    exact ValLattice.eq_bot6 (ge_of_tendsto' lim fun i => (FinSystem.dimOf_le_dimOf2 (iInf_le P i)).trans (h6 i).le)

section Pair
variable {G} {G' : ImpIdemMulEqNe M} (h : ∀ i, G'.ltLt i = G.ltLt i)
include h

theorem mul_eq_zero6 {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  mul_eq_zero9 G ((G'.mapEnd_le_ltLt2 hab).trans (h a).le) le_rfl

theorem mul_eq9 (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← mul_eq_mul10 G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [mul_eq_zero6 h hd, zero_mul]
  · rw [mul_assoc, mul_eq_zero6 (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mul_eq_one (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.eq309 fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, mul_eq9 h, one_mul]

theorem iSup_mapEnd_eq_iSup (i : ℤ) : (G.iSupGeDef i).mapEnd u = G'.iSupGeDef i := by
  rw [G.iSup_mapEnd_eq_iSup_ge_mapEnd_mul]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ mapEnd_mul_le_mapEnd _ _) ?_
  rw [hu]
  exact (congrArg mapEndTopDef (mul_eq9 (fun i => (h i).symm) l)).ge.trans (mapEnd_mul_le_mapEnd _ _)

theorem mul_eq_zero7 {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, mul_eq_zero6 h hab, zero_mul]

theorem mul_eq8 (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, mul_eq9 h]

omit hu in
theorem mul_eq_zero3 (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := mul_eq_zero12 G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, mul_eq_zero6 (fun i => (h i).symm) hab, mul_zero]
  · rw [G.neImpImp a d hd, zero_mul, zero_mul]
end Pair

end CoreLib.ModP.NSAntiAntitoneMap

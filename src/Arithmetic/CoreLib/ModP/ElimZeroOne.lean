module

public import Arithmetic.CoreLib.ProjLine.StepSubStructure
public import Arithmetic.CoreLib.ModP.SubmatrixEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSMemEqGt
open ProjLine ProjLine.NSMemEqGt LatticeSystem.Sub FinSystem MvPolynomialFinDef
variable {K : Type} [Field K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem mapPt_card_eq_add : (mapPtEmbDef p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [mapPtEmbDef, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem eqPt_mapPt_eqAdd_eq (z : OnePoint K → M.F) (R : ℕ) : (eqPtMatrixSymm (mapPtEmbDef p K) z R).eq_add = (p + 1) * R := by
  simp [Data2.eq_add, eqPtMatrixSymm, mapPt_card_eq_add]

theorem eq_eq7 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IntegralIn (y t) R) (v : Fin (mapPtEmbDef p K).card) :
    ∃ t, (eqPtMatrixSymm (mapPtEmbDef p K) (invFunPtEmbVariable p y) R).g v = ptMatrix (ptEmb p t) ∧
      (eqPtMatrixSymm (mapPtEmbDef p K) (invFunPtEmbVariable p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((mapPtEmbDef p K).equivFin.symm v).2
  refine ⟨t, congrArg ptMatrix ht.symm, ?_⟩
  change fn54 R (y (Function.invFun (ptEmb p) ((mapPtEmbDef p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (ptEmb p).injective, (hy t).fn54]

variable (K) in
def elimZeroOne (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def eq_gt (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem elimZero_det_ne_zero (j : OnePoint (ZMod p)) : (elimZeroOne K j).det ≠ 0 := by
  cases j <;> simp [elimZeroOne]

theorem elimAlgebra_eq_det_ne (j : OnePoint (ZMod p)) (a : ZMod p) : (elimAlgebraMapZero (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [elimAlgebraMapZero, Matrix.det_fin_three]

theorem elimAlgebra_eq_one_eq (j : OnePoint (ZMod p)) (a : ZMod p) : elimAlgebraMapZero (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [elimAlgebraMapZero]

theorem elimAlgebra_eq_eqGt_algebraMap (j : OnePoint (ZMod p)) (a : ZMod p) :
    elimAlgebraMapZero (K := K) p j a = eq_gt (algebraMap _ K a) * elimAlgebraMapZero p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [elimAlgebraMapZero, eq_gt, Matrix.mul_apply, Fin.sum_univ_three]

theorem submatrixEq_elimAlgebra_eq_zero (j : OnePoint (ZMod p)) :
    SubmatrixEqZero (elimAlgebraMapZero (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (elimZeroOne K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [elimAlgebraMapZero, elimZeroOne, Equiv.swap_apply_def]

theorem submatrixEq_eqGt_one_swap (a : K) : SubmatrixEqZero (eq_gt a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [eq_gt, Equiv.swap_apply_def]

theorem actOn_prodSum_inv_actOn {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : Mon n → M.W) :
    actOn M.W (prodSumMul g⁻¹ n) (actOn M.W (prodSumMul g n) y) = y := by
  rw [actOn_eq_actOn_mul, ← prodSum_mul_eq_prodSum_mul_prodSum, Matrix.mul_nonsing_inv g hg.isUnit, prodSum_one_matrix_fin_eq_one, actOn_one_matrix_eq2]

variable (P : Plane2 p M) {n : ℕ}

theorem mem_iff_eq_mem {x : Mon n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : Mon n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (boxProdMonEq (elimAlgebraMapZero p j a) (P.z j a) P.c.R n).1 := by
  rw [Plane2.E, mem_one_iff_mem_one_and_mem, boxProdMonEq, prodSum_one_matrix_fin_eq_one, LatticeSystem.Sub.map_one_matrix_eq, mem_boxProd_one_iff_eq_gt_mem]
  simp only [NSDegNatDegree.mem_iInf_one_iff_mem_one]

def eq26 (n i : ℕ) : M.Sub (Mon n) :=
  P.E n ⊓ boxProd fun m : Mon n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem eq_gt_mem_step_sub_one_add {i : ℕ} {j : OnePoint (ZMod p)} {y : Mon n → M.W}
    (hy : actOn M.W (prodSumMul (elimAlgebraMapZero (K := K) p j 0) n) y ∈ (eq26 P n i).1) (m : Mon n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := one_zero_add_one 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := eq296 (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (boxProd fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine mem_boxProd_eq_gt_one (linFactor_det_ne_zero (elimZero_det_ne_zero j) _) ?_
    rw [← (submatrixEq_elimAlgebra_eq_zero j).actOn_prodSum_comp_slice hd]
    refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (slice_one_eq_sub (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : Data2 M (mapPtEmbDef p K).card := eqPtMatrixSymm (mapPtEmbDef p K) (invFunEqGt P.c.z P.z j) P.c.R

theorem actOn_linFactor_ptMatrix_eq {j : OnePoint (ZMod p)} {y : Mon n → M.W}
    (hy : actOn M.W (prodSumMul (elimAlgebraMapZero (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    actOn M.W (linFactorZeroPow (ptMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).fn138 (d + 1)).1 := by
  refine NSDegNatDegree.mem_iInf_one_iff_mem_one.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := eq_eq7 (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (ExistsFinFintypeEq.fn236 ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => ?_, rfl⟩
    have hy' : actOn M.W (prodSumMul (elimAlgebraMapZero (K := K) p j 0) n) y ∈ (eq26 P n 0).1 :=
      ⟨hy, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun m => by simpa using ((mem_iff_eq_mem P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_one_zero_eq (Equiv.swap 0 1) hd r
    simpa [e] using eq_gt_mem_step_sub_one_add P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((mem_iff_eq_mem P).1 hy).2 j a
    rw [elimAlgebra_eq_eqGt_algebraMap, prodSum_mul_eq_prodSum_mul_prodSum, actOn_mul_eq_actOn2] at e
    obtain rfl : actOn M.W (prodSumMul (eq_gt (algebraMap _ K a)) n) y' = y := by
      rw [← actOn_prodSum_inv_actOn (elimAlgebra_eq_det_ne j 0) y, ← e, actOn_prodSum_inv_actOn (elimAlgebra_eq_det_ne j 0)]
    rw [(submatrixEq_eqGt_one_swap _).actOn_prodSum_comp_slice hd, actOn_eq_actOn_mul, ← linFactor_mul_eq_linFactor_mul_linFactor]
    refine le231 (c := -1) (by rw [ptMatrix_det_eq_one]; exact one_ne_zero) ?_
      (fun r r' h => RFiltration.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [ptMatrix, ptEmb, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := slice_one_zero_eq 1 hd r
      simpa [e] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem step_eq_star_theoremPred (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).theoremPredEq ((star P j).fn248 a)).fn275 (ptMatrix OnePoint.infty) P.c := rfl

theorem integralIn_add_one_mul (j : OnePoint (ZMod p)) : IntegralIn (P.H j) ((p + 1) * P.c.R) := by
  have hg : (ptMatrix (K := K) OnePoint.infty).det ≠ 0 := by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  rw [← eqPt_mapPt_eqAdd_eq (K := K) (invFunEqGt P.c.z P.z j)]
  refine ⟨fun a => by simp only [step_eq_star_theoremPred, Data2.fn248, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).theoremPredEq ((star P j).fn248 (-(star P j).eq_add)) = SatIsSaturatedNamespace.const ⊤ := SatIsSaturatedNamespace.ext (funext fun e =>
      (Data2.add_eq_top _ (by rw [Data2.fn248, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (SatIsSaturatedNamespace.const_top_sub_unit e).symm)
    rw [step_eq_star_theoremPred, this, SatIsSaturatedNamespace.const_eq_unit hg, OppositePair.top_eq_top2]
  · have h₀ : (star P j).fn248 ((star P j).eq_add + 1) = 0 := by
      rw [Data2.fn248, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).theoremPredEq 0 = SatIsSaturatedNamespace.const ⊥ :=
      SatIsSaturatedNamespace.ext (funext fun e => (Data2.add_zero_eq_bot _ e).trans (SatIsSaturatedNamespace.const_bot_sub_unit e).symm)
    rw [step_eq_star_theoremPred, h₀, this, SatIsSaturatedNamespace.const_eq_unit hg, OppositePair.bot_eq_bot3]

theorem eq_gt_mem_step {j : OnePoint (ZMod p)} {y : Mon n → M.W} {m : Mon n}
    (hy : actOn M.W (prodSumMul (elimAlgebraMapZero (K := K) p j 0) n) y ∈ (eq26 P n (m.1 1)).1) {π}
    (hπ : MemEqGt P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := one_zero_add_one 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := eq296 (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_one_zero_eq (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).fn248 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [Data2.fn248, Int.ceil_sub_natCast, Int.ceil_natCast, eqPt_mapPt_eqAdd_eq]
    omega
  rw [step_eq_star_theoremPred, idx]
  have := MemEqGt.eq_gt_mem_one2 P.c (𝔟 := (star P j).theoremPredEq _) (by rw [ptMatrix_det_eq_one]; exact one_ne_zero)
    ((star P j).le_add16 le_rfl (actOn_linFactor_ptMatrix_eq P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using eq_gt_mem_step_sub_one_add P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end NSMemEqGt
end CoreLib.ModP

module

public import Arithmetic.CoreLib.ModP.ElimZeroOne

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace CoreLib.ModP
namespace NSMemEqGt
open ProjLine ProjLine.NSMemEqGt LatticeSystem.Sub FinSystem MvPolynomialFinDef MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : Plane2 p M) {n : ℕ}

theorem le_zero14 : P.E n ≤ eq26 P n 0 := fun _ hx =>
  ⟨hx, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun m => by simpa using ((mem_iff_eq_mem P).1 hx).1 m⟩

theorem eq_zero59 {x : Mon n → M.W} (hx : x ∈ (eq26 P n (n + 1)).1) {m : Mon n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (mem_bot_sub_one_iff_eq_zero.1 this) ()

theorem zero_one_eq_bot : eq26 P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => mem_bot_sub_one_iff_eq_zero.2 <| funext fun m =>
  eq_zero59 P hx (by have := one_zero_add_one 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem comp_zero_mem_boxProd {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : Mon (n + 1) → M.W} (hx : x ∈ (boxProdMonEq g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (boxProdMonEq g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := actOn_prodSum_add_one hinv h₀
  rw [actOn_prodSum_inv_actOn hg] at e
  refine ⟨y ∘ up 1, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun m => ?_, ?_⟩
  · simpa [one_eq_one_add] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hy (up 1 m)
  · rw [e, actOn_eq_actOn_mul, ← prodSum_mul_eq_prodSum_mul_prodSum, Matrix.nonsing_inv_mul g hg.isUnit, prodSum_one_matrix_fin_eq_one, actOn_one_matrix_eq2]

theorem dimOf_add_one_add : dimOf (eq26 P (n + 1) (n + 2)) ≤ dimOf (P.E n) := by
  have ker : eq26 P (n + 1) (n + 2) ⊓ pullback (selMat K (up 0)) (⊥ : M.Sub (Mon n)) = ⊥ :=
    le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact eq_zero59 P hx.1 hm
      · obtain ⟨m', rfl⟩ := eq155 hm
        exact congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_selMat_one.1 hx.2)) m'
  rw [dimOf_eq_dimOf_map (selMat K (up 0 : Mon n → _)), ker, dimOf_bot_sub_eq, add_zero]
  refine dimOf_le_dimOf2 fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map_selMat_one.1 hy
  refine (mem_iff_eq_mem P).2 ⟨fun m => ?_, fun j a => comp_zero_mem_boxProd (elimAlgebra_eq_det_ne j a) (elimAlgebra_eq_one_eq j a)
    (((mem_iff_eq_mem P).1 hx.1).2 j a) fun _ => eq_zero59 P hx⟩
  have hm : m.1 0 < n + 1 := by have := one_zero_add_one 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [one_eq_one_add, hm, ← sub_sub] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx.2 (up 0 m)

def aux27 {k : ℕ} (D : Data2 M k) : Data2 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  field16 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.field16 h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def fn215 : Data2 M (mapPtEmbDef p K).card := aux27 (eqPtMatrixSymm (mapPtEmbDef p K) (invFunPtEmbVariable p P.H) ((p + 1) * P.c.R))

theorem one_zero_eq_eqPt : (fn215 P).eqGtTheoremPred.eq20 (1, 0) = eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [eqPtPointOfDef, pointOf] using eq_zero_mul_one _ (fn215 P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem eqAdd_eq_add_one : (fn215 P).eq_add = (p + 1) * ((p + 1) * P.c.R) := eqPt_mapPt_eqAdd_eq (invFunPtEmbVariable p P.H) ((p + 1) * P.c.R)

theorem elimZero_zero_eq_smul (v : Fin (mapPtEmbDef p K).card) :
    ∃ j, ∃ c : K, elimZeroOne K j 0 = c • (fn215 P).g v 0 ∧ (fn215 P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := eq_eq7 (integralIn_add_one_mul P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [fn215, aux27]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [elimZeroOne, ptMatrix, ptEmb, Algebra.algebraMap_eq_smul_one]

theorem eq_gt_slice_finRotate {i : ℕ} (hi : i ≤ n) {x : Mon n → M.W} (hx : x ∈ (eq26 P n i).1) {π}
    (hπ : MemEqGt P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (pdeg (fn215 P) (stepSubStructure P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine mem_pdeg_one _ ((mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := elimZero_zero_eq_smul P v
  obtain ⟨y, -, rfl⟩ := ((mem_iff_eq_mem P).1 hx.1).2 j 0
  refine le231 ((fn215 P).det v) hg
    (fun r r' h => RFiltration.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := slice_one_zero_eq (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (slice_one_eq_sub (Equiv.swap 1 2) _ r).trans (by omega)
    have := eq_gt_mem_step P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [LatticeSystem.actOn_eq_gt_eq]
    exact funext fun r => congrArg π (congrFun ((submatrixEq_elimAlgebra_eq_zero j).actOn_prodSum_comp_slice (Nat.sub_le n i) y).symm r)

theorem dimOf_le_dimOf_add_one_add_dimOf {i : ℕ} (hi : i ≤ n) : dimOf (eq26 P n i) ≤ dimOf (eq26 P n (i + 1)) +
    dimOf (pdeg (fn215 P) (stepSubStructure P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := and_of_exists P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (slice_one_eq_sub (finRotate 3) _ r).trans (by omega)
  refine (dimOf_le_dimOf_eq (selMat K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := pdeg (fn215 P) (stepSubStructure P.c (P.c.R - i)) i (n - i + 1))
    (Z := boxProd fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (dimOf_le_dimOf2 fun x hx => ⟨hx.1.1, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := mem_map_selMat_one.1 hy
    refine mem_one_iff_exists_mem_one_exists.2 ⟨_, eq_gt_slice_finRotate P hi hx hπ, fun r => _ - π _, (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := eq296 (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 (mem_pullback_selMat_one.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (mem_boxProd_one_iff_eq_gt_mem _ _).1 hx.1.2 m

theorem integralIn13 :
    IntegralIn (eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← one_zero_eq_eqPt, ← eqAdd_eq_add_one]
  exact (fn215 P).integralIn13 (by simp)

theorem stepSub_sub_one_zero (i r : ℕ) :
    stepSubStructure P.c (P.c.R - i) ⊓ ((fn215 P).eqGtTheoremPred.eq20 (1, 0)).step ((fn215 P).eq_add - ((mapPtEmbDef p K).card * i + r : ℕ)) ≤
      P.fn151.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [eqAdd_eq_add_one, one_zero_eq_eqPt, mapPt_card_eq_add]
  refine le_trans (inf_le_inf_left _ (RFiltration.anti _ (le_of_eq ?_))) ((stepSub_step_le_ge P.c (integralIn13 P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (RFiltration.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem dimOf_le_dimOf_add (n : ℕ) : dimOf (P.E n) ≤ dimOf (eq26 P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), dimOf (P.fn151.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    stepSubStructure P.c (P.c.R - i) ⊓ ((fn215 P).eqGtTheoremPred.eq20 (1, 0)).step ((fn215 P).eq_add - ((mapPtEmbDef p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, dimOf (P.E n) ≤ dimOf (eq26 P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), dimOf (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using dimOf_le_dimOf2 (le_zero14 P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), dimOf_le_dimOf_add_one_add_dimOf P (n := n) (i := N) (by omega),
        dimOf_pdeg_le_sum (fn215 P) (stepSubStructure P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => dimOf (Y i r)]
  refine Finset.sum_le_sum fun d _ => sum_mem_range_dimOf P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using stepSub_sub_one_zero P i (d - i)

end NSMemEqGt
end CoreLib.ModP

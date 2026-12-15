module

public import Arithmetic.CoreLib.ModP.ExistsMemEqEqActOnBinaryMonomials
public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace CoreLib.ModP.NSAlg
open ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

def fn225 (D : Data2 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := oneComapEqGt ((D.z v).step a)

variable {D : Data2 M k} {b : Fin k → K}
theorem antitone3 (v : Fin k) : Antitone (fn225 D v) := fun _ _ h => oneComap_le_oneComap ((D.z v).anti (Int.cast_le.2 h))
theorem eq_bot2 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : fn225 D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = ptMatrix (b v : OnePoint K))
include hg
theorem injective10 : Function.Injective b := fun v w h => by_contra fun x2 => by
  simpa [hg, ptMatrix, h] using D.field16 x2
theorem mul_eq_prodSub_eq : D.mul11 = prodSubPow b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, linFactor, ptMatrix, sub_eq_add_neg]
theorem mem_one_mem_one {e : ℕ} {x : Fin e → M.W} : x ∈ (D.fn138 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ fn225 D v (D.R v - (j : ℕ))) ∧ actOn M.W (linFactorZeroPow (ptMatrix (b v : OnePoint K)) e) u = x := by
  rw [Data2.fn138, ← Finset.inf_univ_eq_iInf, LatticeSystem.Sub.mem_inf_one_iff]
  simp only [Finset.mem_univ, forall_const, LatticeSystem.Sub.mem_map_one_iff_exists_mem_one, mem_boxProd_one_iff_eq_gt_mem, hg, fn225, mem_oneComap_iff_eq_gt_mem, Int.cast_sub, Int.cast_natCast]

theorem struct_prodSub_inv_smul {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.fn138 e).1) {c : ℤ} (hc : c + e ≤ D.eq_add + 1) :
    Struct38 b (fn225 D) c ((fn30 (prodSubPow b D.R))⁻¹ • eqEq K e x) := by
  refine ⟨fun v => ?_, fun s hs => smul_mem_spanAbs (inv_mem2 (prodSub_eval_ne_zero _ hs)) (mem_spanAbs_onePoint_top (existsMem_eqEq_actOn_binaryMonomials s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_one_mem_one hg).1 hx v
    obtain ⟨q, hq, e⟩ := eval_ne_zero_and D.R (injective10 hg) v
    rw [eqEq_actOn_linFactor_ptMatrix, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert genPt_pow_sub_smul_tensor_mem _ (inv_mem2 hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, sub_eq_genPt, neg_sub, zpow_sub₀ (genPt_ne_zero _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [eqEq_eq, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine tensor_mem_spanAbs (pow_mul_div_mem c (prodSub_ne_zero _ _) ?_) trivial
    rw [natDegree_X_pow, prodSub_natDegree_eq_sum]
    have := j.2
    rw [Data2.eq_add] at hc
    omega

theorem eqEq_mem_gen {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.fn138 e).1) {c : ℤ} (hc : c + e ≤ D.eq_add + 1) :
    eqEq K e x ∈ gen b (fn225 D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (ne_zero43 (prodSub_ne_zero b D.R)))).1
    (Submodule.subset_span (struct_prodSub_inv_smul hg hx hc))

theorem eqEq_mem_gen3 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.addOne e e').1) {c : ℤ}
    (hc : c + e ≤ D.eq_add + 1) : eqEq K e' x ∈ gen b (fn225 D) c := by
  have tendstoAtTop : (D.addOne e e').1 ≤ ((gen b (fn225 D) c).restrictScalars K).comap (eqEq K e') := by
    rw [Data2.addOne, ← Finset.sup_univ_eq_iSup, LatticeSystem.Sub.sup_one_eq_sup]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, eqEq_actOn_mulMatrix_eq hi]
    exact Submodule.smul_mem (gen b (fn225 D) c) _ (eqEq_mem_gen hg hγ hc)
  exact tendstoAtTop hx

theorem eqEq_mem_gen2 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.add3 e e).1) {c : ℤ} (hc : c + e ≤ D.eq_add + 1) :
    eqEq K e y ∈ gen b (fn225 D) c := by
  have h := eqEq_mem_gen3 hg (c := c) (by omega) (LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.1 hy) (by omega)
  rw [mul_eq_prodSub_eq hg, eqEq_actOn_mulMatrix_eq (by simp [prodSub_natDegree_eq_sum, Data2.eq_add, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (ne_zero43 (prodSub_ne_zero _ _))).1 h

theorem mem_sub {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ fn83 (b v) (fn225 D v))
    (h : ∑ j : Fin e, fn30 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = fn30 (prodSubPow b D.R) • w) (j : Fin e) :
    u j ∈ fn225 D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := eval_ne_zero_and D.R (injective10 hg) v
  have hr := genPt_pow_sub_one (antitone3 v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine eq_zero11 (c := b v) (fun j => φ (u j)) j
    (sub_pow_dvd2 (mul_mem (mem_alg_onePoint (b v) q) hr) ?_)
  have hu : genPt (b v) ^ D.R v = genPt (b v) ^ ((j : ℕ) + 1) * genPt (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (genPt_ne_zero _)]
    congr 1; push_cast; ring
  rw [← sum_tensor_eq_sum, h, map_smul, e, map_mul, map_pow, sub_eq_genPt, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem eqEq_eq_prodSub_smul {c : ℤ} {w} (hw : Struct38 b (fn225 D) c w) {e : ℕ} (he : (D.eq_add : ℤ) < c + e) :
    ∃ x ∈ (D.fn138 e).1, eqEq K e x = fn30 (prodSubPow b D.R) • w := by
  have hP := ne_zero43 (prodSub_ne_zero b D.R)
  obtain ⟨e', y, hy⟩ := eq_eqEq (w := fn30 (prodSubPow b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact smul_mem_spanAbs (mem_alg_onePoint s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := eval_ne_zero_and D.R (injective10 hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, sub_eq_genPt]
      exact smul_mem_spanAbs (mem_alg_onePoint _ q) (genPt_pow_smul_mem  (eq_bot2 v) (hw.node v))
  obtain ⟨x, hx⟩ := eqEq_eq_eqEq_of_exists_fin y (prodSub_ne_zero b D.R) (c := c) (e := e) (by rwa [prodSub_natDegree_eq_sum])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (mem_one_mem_one hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (linFactorZeroPow (ptMatrix (b v : OnePoint K)) e).det :=
    (linFactor_det_ne_zero (by rw [ptMatrix_det_eq_one]; exact one_ne_zero) e).isUnit
  have hu : actOn M.W (linFactorZeroPow (ptMatrix (b v : OnePoint K)) e)
      (actOn M.W (linFactorZeroPow (ptMatrix (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [actOn_eq_actOn_mul, Matrix.mul_nonsing_inv _ hd, actOn_one_matrix_eq2]
  exact ⟨_, mem_sub hg v (hw.node v) (by rw [← eqEq_actOn_linFactor_ptMatrix, hu, hx, hy]), hu⟩

theorem mem_oneComap_one_step {c : ℤ} {w} (hw : w ∈ gen b (fn225 D) c) {s : K} {x : M.W} (hx : ExistsMemSpanAbs s w x) :
    x ∈ oneComapEqGt ((D.eqGtTheoremPred.eq20 (s, 1)).step c) := by
  refine mem28 (D.theoremPredEq (D.fn248 c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := eqEq_eq_prodSub_smul hg hw (e := D.fn248 c) (by rw [Data2.fn248, Int.ceil_intCast]; omega)
  exact ⟨_, prodSub_ne_zero b D.R, _, y, D.le_add16 le_rfl hy, e.symm⟩

theorem aux228 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ oneComapEqGt ((D.eqGtTheoremPred.eq20 (s, 1)).step c)) :
    ∃ w ∈ gen b (fn225 D) c, ExistsMemSpanAbs s w x := by
  rw [D.step_eq_theoremPred, D.theoremPred_eq_add_map _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ existsMem_eqEq_actOn_binaryMonomials s _ y⟩
  rcases le_or_gt (c + D.fn248 c) (D.eq_add + 1) with hc | hc
  · exact eqEq_mem_gen2 hg hy hc
  · have h₀ : D.fn248 c = 0 := by rw [Data2.fn248, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.fn248 c)) := h₀ ▸ Fin.isEmpty
    simp [eqEq_eq]

end CoreLib.ModP.NSAlg

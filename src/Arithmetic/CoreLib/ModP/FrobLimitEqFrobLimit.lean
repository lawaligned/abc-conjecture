module

public import Arithmetic.CoreLib.ModP.PtEmb
import Arithmetic.CoreLib.ModP.MemIffTransSubtype

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine NSMemIffMem
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K}
theorem eqPt_eq_eqPt_eq {k : ℕ} (D : Data2 M k) (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : eqPtPointOfDef N z R s = D.eqGtTheoremPred.eq20 (pointOf s) := by
  rw [MemIffMem.eqPt_eq_eqPt_eq (nd := ⟨nd, injective3 D hg⟩) hN]
  exact (pointOf_eq_eqPt _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).fn54.symm.trans (congrArg (fn54 R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → bool2 M) (s : OnePoint K)
omit [Infinite K] in
theorem ptEmb_eq_ptEmb_and [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    fn21 p e (ptEmb (K := K) p v) = ptEmb p v ∧ (Struct34.frobIter K p).up e (ptEmb (K := K) p v) = ptEmb p v := by
  have up : (Struct34.frobIter K p).up e (ptEmb (K := K) p v) = ptEmb p v := by
    cases v with
    | infty => rfl
    | coe a => exact (frobIter_onePoint_eq_pow p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, fn21, Struct34.eq192, up], up⟩
theorem tendsto_invSmul_frobIter_atTop : Tendsto (invSmulEqGt (Struct34.frobIter K p) N z s) atTop (𝓝 (frobLimit p N z s)) := by
  rw [(memIff_transSubtype N).invSmul_eq_mulPow_eq, (memIff_transSubtype N).frobLimit_eq_eq_gt]
  exact tendsto_mulPow_atTop_nonemptyEq ..
theorem frobLimit_eq_eqPt {R : ℕ} (hz : ∀ v ∈ N, IntegralIn (z v) R) : frobLimit p N z s = eqPtPointOfDef N z R s := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).eqPt_eq_eqPt_eq]
  exact nonemptyEq_eq_eqPt _ _ _ _ fun v => hz _ ((memIff_transSubtype N).mem61 v)
theorem frobLimit_eq_pointOf {k : ℕ} (D : Data2 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : frobLimit p N z s = D.eqGtTheoremPred.eq20 (pointOf s) := by
  have hR : ∀ v, D.R v ≤ D.eq_add := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [frobLimit_eq_eqPt p N z s (R := D.eq_add) fun v fn94 => ?_, eqPt_eq_eqPt_eq D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 fn94
  exact hz i ▸ (D.int i).mono (hR i)
theorem frobLimit_eq_frobLimit2 (h : ∀ v ∈ N, z v = z' v) : frobLimit p N z s = frobLimit p N z' s := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).frobLimit_eq_eq_gt]
  exact congrArg (nonemptyEqZero p _ · s) (funext fun v => h _ ((memIff_transSubtype N).mem61 v))
theorem frobLimit_eq_frobLimit3 {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    frobLimit p N' z s = frobLimit p N z s := by
  obtain ⟨e, he, off⟩ := (memIff_transSubtype N).eq_eqEq (memIff_transSubtype N') h
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N').frobLimit_eq_eq_gt]
  exact nonemptyEq_eq_nonemptyEq _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((memIff_transSubtype N').mem61 w) (off w hw)
theorem dist_frobLimit_le_sum_mem_dist : dist (frobLimit p N z s) (frobLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).sum_eq_sum4]
  exact dist_nonemptyEq_le_sum_dist ..
theorem frobLimit_eq_gt_zero : frobLimit p N (fun _ => (0 : bool2 M)) s = 0 := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, nonemptyEq_eq_nonemptyEq p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, nonemptyEq_eq_zero]
theorem nrm_frobLimit_le_sum_mem_nrm : nrm (frobLimit p N z s) ≤ ∑ v ∈ N, nrm (z v) := by
  simpa only [frobLimit_eq_gt_zero, nrm] using dist_frobLimit_le_sum_mem_dist p N z (fun _ => 0) s
theorem sum_mem_inner__le2 (u : bool2 M) : ∑ v ∈ N, inner_ (z v) u ≤ inner_ (frobLimit p N z s) u := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).sum_eq_sum4]
  exact sum_inner__le_inner_ ..
theorem frobLimit_average_eq_sum : (frobLimit p N z s).average = ∑ v ∈ N, (z v).average := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).sum_eq_sum4, nonemptyEq_average_eq_sum]
theorem frobLimit_lawOn_eq_frobLimit (s' : OnePoint K) : (frobLimit p N z s).lawOn = (frobLimit p N z s').lawOn := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).frobLimit_eq_eq_gt]
  exact nonemptyEq_lawOn_eq_nonemptyEq ..
theorem nrm_frobLimit_eq_nrm_frobLimit (s' : OnePoint K) : nrm (frobLimit p N z s) = nrm (frobLimit p N z s') :=
  (sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [RFiltration.nrm_pow_eq_integral, RFiltration.nrm_pow_eq_integral, frobLimit_lawOn_eq_frobLimit p N z s s'])
theorem frobLimit_step_le_frobLimit_step (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (frobLimit p N z s).step a ≤ (frobLimit p N z' s).step a := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).frobLimit_eq_eq_gt]
  exact nonemptyEq_le_nonemptyEq _ _ _ _ _ (fun v => h _ ((memIff_transSubtype N).mem61 v)) a
theorem frobLimit_eq_gt_aux (c : OnePoint K → ℝ) :
    frobLimit p N (fun v => (z v).aux30 (c v)) s = (frobLimit p N z s).aux30 (∑ v ∈ N, c v) := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).sum_eq_sum4, nonemptyEq_eq_gt_aux]
theorem frobLimit_eq [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : frobLimit p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [MemIffMem.frobLimit_eq_eq_gt (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], nonemptyEq_eq_zero_one]
  rfl
theorem frobLimit_eq2 (a : OnePoint K) : frobLimit p {a} z s = z a := by
  rw [MemIffMem.frobLimit_eq_eq_gt (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    nonemptyEq_eq_zero2]
  rfl
theorem frobLimit_image_eq_gt [DecidableEq (OnePoint K)] (e : ℕ) :
    frobLimit p (N.image (fn21 p e)) (fun v => (p : ℝ≥0) ^ e • z ((Struct34.frobIter K p).up e v)) (fn21 p e s) =
      (p : ℝ≥0) ^ e • frobLimit p N z s := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, MemIffMem.frobLimit_eq_eq_gt (N := N.image (fn21 p e)) ((memIff_transSubtype N).fn113 (injectiveDefEq _ e)),
    ← eq_ge_zero_pow (K := K), ← nonemptyEq_trans_injectiveDef_eq_gt_smul_eq]
  simp only [Function.Embedding.trans_apply, injectiveDefEq, Function.Embedding.coeFn_mk, Struct34.eq196]
theorem frobLimit_map_ptEmb_eq [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    frobLimit p (C.map (ptEmb p)) (fun v => (p : ℝ≥0) ^ e • z v) (fn21 p e s) =
      (p : ℝ≥0) ^ e • frobLimit p (C.map (ptEmb p)) z s := by
  classical
  have fixed : (C.map (ptEmb p)).image (fn21 p e) = C.map (ptEmb (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (ptEmb_eq_ptEmb_and p e v).1
  rw [← frobLimit_image_eq_gt, fixed]
  refine frobLimit_eq_frobLimit2 _ _ _ _ _ fun v fn94 => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 fn94
  rw [(ptEmb_eq_ptEmb_and p e c).2]
theorem frobLimit_image_smul_eq [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    frobLimit p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = frobLimit p N z s := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt,
    MemIffMem.frobLimit_eq_eq_gt (N := N.image (γ • ·)) ((memIff_transSubtype N).fn113 (MulAction.toPerm γ).toEmbedding),
    nonemptyEq_smul_eq_nonemptyEq p (transSubtypeTheorem N) _ s γ fun _ => rfl]
  simp
theorem frobLimit_eq_gt_eq2 {M' : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A) :
    frobLimit p N (fun v => FinSystem.fn101 φ hφ (z v)) s = FinSystem.fn101 φ hφ (frobLimit p N z s) := by
  rw [(memIff_transSubtype N).frobLimit_eq_eq_gt, (memIff_transSubtype N).frobLimit_eq_eq_gt, nonemptyEq_eq_gt_eq]
end CoreLib.ModP

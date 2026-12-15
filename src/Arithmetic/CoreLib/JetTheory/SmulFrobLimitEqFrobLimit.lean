module
public import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt
public import Arithmetic.CoreLib.ModP.CurveReduction
public import Arithmetic.CoreLib.ModP.InclOfEqInclOfEq
import Arithmetic.CoreLib.ModP.WithinAndSupportSubset
import all Arithmetic.CoreLib.ModP.DistUnitEqDist

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSPlane
open MetricCone Convexity ModP NSEqvIsFlat
variable {p : ℕ} [Fact p.Prime]

section Curves
variable {M : FinSystem.{0} (Fbar p)} {N : Finset (OnePoint (Fbar p))} {z z' : OnePoint (Fbar p) → M.F}

theorem struct_frobLimit {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.Struct39 n n' (z v)) (s) :
    MetricCone.Struct39 n n' (frobLimit p N z s) :=
  (RFiltration.Opposite.eq_pred_iff hn _).1 (pred_frobLimit2 p N z s hn fun v fn94 => (RFiltration.Opposite.eq_pred_iff hn _).2 (hk v fn94))

theorem frobLimit_eq_eq_gt2 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.Struct39 n n' (z v))
    (a : OnePoint (Fbar p) → ℝ≥0) (s) :
    frobLimit p N (fun v => z v ⊞₂ a v • n) s = frobLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  frobLimit_eq_gt_smul p N z s hn (fun v fn94 => (RFiltration.Opposite.eq_pred_iff hn _).2 (hk v fn94)) a

theorem frobLimit_eq_gt_eq {P : Set M.F} (hP : ZeroZero P) {x : OnePoint (Fbar p) → M.F}
    {φ : OnePoint (Fbar p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, Struct61 P (x v) (φ v)) {y : M.F}
    (hy : Struct61 P y fun u => ∑ v ∈ N, φ v u) (s) : frobLimit p N (fun v => z v ⊞₂ x v) s = frobLimit p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, Struct61 P y (fun u => ∑ v ∈ D, φ v u) ∧
      frobLimit p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = frobLimit p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, Struct61.trivObj hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', opposite2, par⟩ := (hx a).aux503
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v fn94 => by
        split_ifs
        exacts [hP.box _ (hz v fn94) _ (hx v).mem, hz v fn94]
      have one := frobLimit_eq_eq_gt2 opposite2 (fun v fn94 => par _ (mem v fn94)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.Struct39.eq520 opposite2 (struct_frobLimit opposite2 (fun v fn94 => par _ (hz v fn94)) s) (par y hy.mem), ← e, ← one]
      refine frobLimit_eq_frobLimit2 p _ _ _ _ fun v _ => ?_
      by_cases fn94 : v = a
      · simp [fn94, ha]
      · simp [fn94]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.eq301 hy' fun _ _ => rfl, ← e]
  exact frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => (ite_eq_left fn94).symm

theorem zero_eq_zero17 (h : ∀ s ∉ N, frobLimit p N z s = frobLimit p N z' s) : zero7 p N z = zero7 p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, nrm (frobLimit p N z s) = r) → inner_ (zero7 p N z) (zero7 p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((zero7 p N z).tendsto_eq_gt_inner__cofinite_inner_ (zero7 p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [zero_eq_frobLimit, ← h s hs, inner__eq_nrm_pow2, hr s hs]))
  have left := prod _ fun s _ => (nrm_zero_eq_nrm p N z s).symm
  have right := prod _ fun s hs => (congrArg nrm (h s hs)).trans (nrm_zero_eq_nrm p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [dist_pow_eq_pow_add]
  linarith

theorem frobLimit_map_ptEmb_eq_eqGt_eq_gt (C : Finset (OnePoint (ZMod p))) (z : OnePoint (Fbar p) → M.F) (s) :
    frobLimit p (C.map (ptEmb p)) z (ptEmb p s) = eqGtEq5 p C (fun v => z (ptEmb p v)) s :=
  frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 fn94
    rw [Function.leftInverse_invFun (ptEmb p).injective]
end Curves

variable {W : ModPSystem p} {j : ℕ}

theorem smul_frobLimit_eq_frobLimit (σ : Ren) (N) (z : OnePoint (Fbar p) → W.M.F) (s) :
    σ • frobLimit p N z s = frobLimit p N (fun v => σ • z v) s :=
  (frobLimit_eq_gt_eq2 p _ _ _ (W.act.hom σ) (W.fintypeSubDimOf σ Unit)).symm

variable [W.IsDense] {g : fn85 p j} {β : OnePoint (Fbar p) → ℕ →₀ ℝ} {z : OnePoint (Fbar p) → W.M.F}

theorem existsSupported_sum_mem_frobLimit {d : ℕ} {N : Finset (OnePoint (Fbar p))} (hz : ∀ v ∈ N, ExistsSupportedAndPred d g (β v) (z v)) (s) :
    ExistsSupportedAndPred d g (∑ v ∈ N, β v) (frobLimit p N z s) := by
  obtain ⟨I, on, hI⟩ := mem_supportedIn_and_coordIdx fun v fn94 => (hz v fn94).1
  refine smul_eqGt_eq_eqGt_of_existsSupported_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    struct_frobLimit (opposite_ofRV_coordsOn_leSub _) (fun v fn94 => (smul_eqGt_eq_eqGt_of_existsSupported_iff.1 (hz v fn94)).2.1) s, fun σ hσ => ?_⟩
  · rw [smul_frobLimit_eq_frobLimit]
    exact frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => on v fn94 a I' ha hd
  · rw [← frobLimit_eq_gt_eq zeroZero_pred (fun v fn94 => mem_pred3 (on v fn94) hI g) (fun v => struct_pred_eq_gt eqGtMul g (β v))
      (struct_pred_sum_mem eqGtMul g N β), smul_frobLimit_eq_frobLimit]
    exact frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => (smul_eqGt_eq_eqGt_of_existsSupported_iff.1 (hz v fn94)).2.2 σ hσ

variable {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : ModP.Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
include h hG

theorem atTop_sum_mem_frobLimit {N : Finset (OnePoint (Fbar p))} (hz : ∀ v ∈ N, AtTopAndInner_ G g (β v) (z v)) (s) :
    AtTopAndInner_ G g (∑ v ∈ N, β v) (frobLimit p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, within_and_support_subset g (∑ v ∈ N, β v)] with d a b
  have prec := existsSupported_sum_mem_frobLimit (fun v fn94 => (a v fn94).1) s
  refine ⟨prec, le_antisymm (inner__one_le_inner_ h hG b.1 b.2 prec) ?_⟩
  rw [inner__one_evens_sum h hG b.1, ← Finset.sum_congr rfl fun v fn94 => (a v fn94).2, inner__eq_inner_]
  simpa only [inner__eq_inner_ (one8 G d)] using sum_mem_inner__le2 p N z s (one8 G d)

theorem frobLimit_map_ptEmb_eq2 (O : FinSystemVecNe D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (ptEmb p), AtTopAndInner_ G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.eq53 (frobLimit p (C.map (ptEmb p)) z (ptEmb p s)) = frobLimit p (C.map (ptEmb p)) (fun v => O.eq53 (z v)) (ptEmb p s) := by
  rw [frobLimit_map_ptEmb_eq_eqGt_eq_gt, frobLimit_map_ptEmb_eq_eqGt_eq_gt]
  exact eqGt_eq_gt2 h hG O.T C (fun v fn94 => hz _ (Finset.mem_map_of_mem _ fn94)) s

theorem frobLimit_map_ptEmb_eq_frobLimit_map_ptEmb (O : FinSystemVecNe D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (ptEmb p), AtTopAndInner_ G g (β v) (z v)) {s} (hs : s ∉ C.map (ptEmb p)) :
    O.eq53 (frobLimit p (C.map (ptEmb p)) z s) = frobLimit p (C.map (ptEmb p)) (fun v => O.eq53 (z v)) s := by
  refine unit_frobLimit_eq_frobLimit p _ z O.T.eq53 (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [nrm_frobLimit_eq_nrm_frobLimit p _ _ s (ptEmb p OnePoint.infty), nrm_frobLimit_eq_nrm_frobLimit p _ z s (ptEmb p OnePoint.infty),
    ← frobLimit_map_ptEmb_eq2 h hG O hz, O.nrm_eq_nrm4]

end CoreLib.JetTheory.NSPlane

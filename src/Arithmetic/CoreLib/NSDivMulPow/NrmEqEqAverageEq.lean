module

public import Arithmetic.CoreLib.NSDivMulPow.NrmAverageLe
public import Arithmetic.CoreLib.NSDivMulPow.BddBddAboveMid

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace NSDivMulPow
variable {A : GlobalSystem} (d : DegreeFn A) (ν : A.Struct24) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : RenamingGroup CoordIdx) : A.Struct24 :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.smul_eq_smul_eq ℓ g _).1.trans (ν.fn269 ℓ)⟩
def eq7 (s : Finset (Fin B)) : A.Struct24 := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.fn269⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) PosPath.o * Real.log ℓ

theorem zero_le_log3 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem zero_le_size (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (zero_le_log3 ℓ)

theorem size_move_eq_size (g : RenamingGroup CoordIdx) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.smul_eq_smul_eq ℓ g (ν.n ℓ)).2]; rfl

theorem univ_eq3 : eq7 ν c .univ = ν := by simp [eq7]

theorem subSum_move_eqEq_eq (g : RenamingGroup CoordIdx) (hy : A.RangeStepFinite y) : d.subSumMem (move ν g) (A.toFieldSystem.eqEq9 g y) = d.subSumMem ν y := by
  rw [DegreeFn.subSumMem, DegreeFn.subSumMem, d.eqEq_eq5 g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.smul_eq_smul39 ℓ g y y _).2)

theorem subSum_eqEq_eq_subSum {g : RenamingGroup CoordIdx} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.RangeStepFinite y) :
    d.subSumMem ν (A.toFieldSystem.eqEq9 g y) = d.subSumMem ν y := by
  rw [← subSum_move_eqEq_eq d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem stepEq_eqEq (g : RenamingGroup CoordIdx) {δ R : ℝ} (h : StepEqStep y δ R) : StepEqStep (A.toFieldSystem.eqEq9 g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem eqEq_average_eq_eqEq_average (g : RenamingGroup CoordIdx) (y : A.M.F) : (A.toFieldSystem.eqEq9 g y).average2 = A.toFieldSystem.eqEq9 g y.average2 := by
  rw [RFiltration.average2, A.toFieldSystem.eqEq_average_eq_average]; rfl

theorem nrm_eqEq_average_eq (g : RenamingGroup CoordIdx) (y : A.M.F) : nrm (A.toFieldSystem.eqEq9 g y).average2 = nrm y.average2 := by
  rw [eqEq_average_eq_eqEq_average, nrm, nrm, ← (A.toFieldSystem.isometry_eqEq g).dist_eq y.average2 0, A.toFieldSystem.aux485]

theorem sub_le_dist_average (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.average2 z.average2 * dist (ν.n ℓ) PosPath.o := by
  have := ((A.pl ℓ).of_dist_le y z).2.2.2.2 _ _ (ν.fn269 ℓ) (A.pl ℓ).eq_zero109
  rw [(A.pl ℓ).eq_zero91, (A.pl ℓ).eq_zero91, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem sub_subSum_le_mul (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.RangeStepFinite y) :
    -d.subSumMem (eq7 ν c s) y ≤ B * a * nrm y.average2 := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) PosPath.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have eq33 : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) PosPath.o * Real.log ℓ) * nrm y.average2 := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (zero_le_log3 ℓ)) (zero_le_nrm _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).abs_le_mul_dist y (ν.n ℓ))) (zero_le_log3 ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (zero_le_nrm y.average2)
  rw [DegreeFn.subSumMem]
  simp only [eq7]
  linarith [d.zero_le2 hy]

theorem univ_sub_erase_eq (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    fn235 d (eq7 ν c .univ) Λ y - fn235 d (eq7 ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [fn235, DegreeFn.subSumMem, eq7, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem univ_sub_erase_sub (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (fn235 d (eq7 ν c .univ) Λ y - fn235 d (eq7 ν c (Finset.univ.erase i)) Λ y) -
      (fn235 d (eq7 ν c .univ) Λ z - fn235 d (eq7 ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.average2 z.average2 := by
  rw [univ_sub_erase_eq, univ_sub_erase_eq, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (sub_le_dist_average ν ℓ y z) (zero_le_log3 ℓ)
  linarith

theorem ofCoords_le_ofCoords {I J : Finset CoordIdx} (h : I ⊆ J) : fn26 (ofCoords J) ≤ fn26 (ofCoords I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem eqEq_eq9 {I : Fin B → Finset CoordIdx} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ fn26 (ofCoords (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : RenamingGroup CoordIdx} (hg : g ∈ fn26 (ofCoords (s.biUnion I))) (hy : A.RangeStepFinite y) :
    fn235 d (eq7 ν c s) Λ (A.toFieldSystem.eqEq9 g y) = fn235 d (eq7 ν c s) Λ y := by
  rw [fn235, fn235, nrm_eqEq_average_eq, subSum_eqEq_eq_subSum d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (ofCoords_le_ofCoords (Finset.subset_biUnion_of_mem I hs) hg)

theorem le123 [NeZero B] {I : Fin B → Finset CoordIdx} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ fn26 (ofCoords (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.ZeroLtImp14 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ Pred59 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.subSumMem ν z ≤ Λ / 2 * nrm z.average2 ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (zero_le_size ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ Pred59 A δ (r * δ), fn235 d (eq7 ν c s) Λ y ≤ B * a * nrm y.average2 := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (sub_subSum_le_mul d ν c ha s hy.1)
  have h6 : ∀ s, BddBddAboveMid (Pred59 A δ (r * δ)) RFiltration.average2 Λ ε (fn235 d (eq7 ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (nrm_average_le2 (totalOf_eq_one A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := add_div_add_mul d (eq7 ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, imp2⟩ := mem_univ_le_univ (X := A.M.F) ⟨0, A.toFieldSystem.aux485⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.eqEq9 g, stepEq_eqEq g hy.2⟩) eqEq_average_eq_eqEq_average hΛ hε a0 h6
    (fun s g hg y hy => eqEq_eq9 d ν c fixed Λ s hg hy.1) fun i y _ z _ => univ_sub_erase_sub d ν c ha Λ i y z
  have small : nrm y.average2 ≤ dist y.average2 q := by
    have := RFiltration.dist_average_le_dist_average (totalOf_eq_one A) y.average2 q
    rwa [RFiltration.average_eq_average2 (totalOf_eq_one A), A.average_eq_zero3 q hq] at this
  refine ⟨nrm y.average2, (pow_le_pow_left₀ (zero_le_nrm _) small 2).trans (by simpa using imp2), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [univ_eq3, fn235] at this
  linarith

end NSDivMulPow
end CoreLib

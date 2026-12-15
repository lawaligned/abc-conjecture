module

public import Arithmetic.CoreLib.FinSystem.FinSystemMassTotalOf
public import Arithmetic.CoreLib.CoordIdxImpCoordIdx
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone FinSystem

theorem VarPath.Tame.eq_trivObj {x : VarPath CoordIdx} {I I' : Finset CoordIdx} (h : x.Tame I) (h' : x.Tame I')
    (hd : Disjoint I I') : x = .trivObj := by
  have h₀ := h.inter2 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs with ht
  · rw [h₀.neg t ht, NeZeroImp.offPart_empty_finset_eq, inf_bot_eq]
  · exact top_unique (NeZeroImp.ofCoords_empty_finset_eq.ge.trans (h₀.pos t (not_le.1 ht)))

theorem VarPath.ofCoords_ne_trivObj {I : Finset CoordIdx} (hI : I.Nonempty) : VarPath.F (ofCoords I) ≠ .trivObj := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : ofCoords I = ⊤ := by simpa [VarPath.F, VarPath.trivObj, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : ofCoords I (fun _ => 0) fun k => ⟨1, Alphabet.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using NeZeroImp.ofCoords_iff_mem_eq.1 h₂ n hn

namespace FinSystemZeroMass
variable (m : FinSystemZeroMass CoordIdx)

abbrev fn129 (I : Finset CoordIdx) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | LatticeSystem.Struct70 (absExistsAnd VarPath.PosPath m.F I) ι S}
abbrev top (I : Finset CoordIdx) : m.M.F := m.F (.F (ofCoords I))

variable {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx}
theorem step2 (hx : x.PosPath) (h : x.Tame I) : Step2 (m.fn129 I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem step_top (I : Finset CoordIdx) : Step2 (m.fn129 I) (m.top I) :=
  m.step2 (VarPath.posPath le_rfl) (VarPath.tame4 le_rfl)
theorem average_eq_zero6 (I : Finset CoordIdx) : (m.top I).average = 0 :=
  (m.rep.average_eq2 plusImp_posPath_varPath_imp m.structUnit (VarPath.posPath le_rfl)).1
theorem top_lawOn_eq_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).lawOn {a} = 0 :=
  m.rep.lawOn_eq_zero2 plusImp_posPath_varPath_imp m.structUnit (VarPath.posPath le_rfl) (VarPath.ofCoords_ne_trivObj hI) a
theorem lift_eq_smul_top (I : Finset CoordIdx) (ϱ : ℝ≥0) : m.F (VarPath.trivObj.lift ϱ I) = ϱ • m.top I := by
  rw [m.lift_eq_smul_ofCoords plusImp_posPath_varPath_imp.zero VarPath.trivObj_varPath_tame, m.rep.zero, zero_eq]
theorem smul_top_lift_eq (h : x.Tame I) {ϱ : ℝ} (h6 : 0 ≤ ϱ) (hc : (x.lift ϱ I).PosPath) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_eq_lift_add, m.lift_eq_smul_ofCoords hc (h.lift h6)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → VarPath CoordIdx) (β : κ → ℝ)

def eqGtLift (I I' : Finset CoordIdx) (ϱ arg38 : ℝ) : ℝ :=
  fn254 v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift arg38 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem eqGt_eq_eqGt10 (ϱ arg38 : ℝ) : m.eqGtLift v y y' β I I' ϱ arg38 = m.eqGtLift v y' y β I' I arg38 ϱ := by
  simp only [eqGtLift, eq70 (m.F ((y _).lift ϱ I))]

variable {v y y'} (fn94 : ExistsEqOne v) (hd : Disjoint I I') (hy : ∀ i, (y i).Tame I) (hy' : ∀ i, (y' i).Tame I')
  {h8 : ℝ} (h₀ : 0 ≤ h8) (ch : ∀ ϱ ≥ h8, ∀ i, ((y i).lift ϱ I).PosPath) (ch' : ∀ ϱ ≥ h8, ∀ i, ((y' i).lift ϱ I').PosPath)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem eqGt_eq_finiteEq_eq {ϱ : ℝ} (h6 : h8 ≤ ϱ) : m.eqGtLift v y y' β I I' ϱ ϱ =
    finiteEqOfFinite m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : ImpImp4 CoordIdx ρ κ).eqGtDefDefRescaleImpImp (VarPath.lift ϱ (I ∪ I'))) := by
  rw [finiteEq_eq_gt, eqGtLift]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ h6 i) (ch' ϱ h6 i) ((hy i).lift (h₀.trans h6)) ((hy' i).lift (h₀.trans h6)) hd,
    ← VarPath.add_lift_union_eq (hy i) (hy' i) hd (h₀.trans h6)]
  rfl

include fn94
theorem eqGt_le_eqGt2 {ϱ σ arg38 : ℝ} (h6 : h8 ≤ ϱ) (hσ : ϱ ≤ σ) (h9 : h8 ≤ arg38) :
    m.eqGtLift v y y' β I I' σ arg38 ≤ m.eqGtLift v y y' β I I' ϱ arg38 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := eq_gt_le_add_card_mul_average m.mass fn94 (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift arg38 I')) β
  rw [RFiltration.smul_average_eq_mul, average_eq_zero6, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [eqGtLift]
  congr 1
  funext i
  rw [← m.smul_top_lift_eq (hy i) (h₀.trans h6) (ch ϱ h6 i)]
  exact Indep.eq463 (m.prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _)
    ((m.step_top I).smul (LatticeSystem.closed2_eq_gt_abs _) τ) (m.step2 (ch ϱ h6 i) ((hy i).lift (h₀.trans h6)))
    (m.step2 (ch' arg38 h9 i) ((hy' i).lift (h₀.trans h9)))

theorem le_eqGt2 {L : ℝ} (lim : Tendsto (fun ϱ => m.eqGtLift v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ arg38 : ℝ}
    (h6 : h8 ≤ ϱ) (h9 : h8 ≤ arg38) : L ≤ m.eqGtLift v y y' β I I' ϱ arg38 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop arg38] with σ h h'
  refine (m.eqGt_le_eqGt2 β fn94 hd hy hy' h₀ ch ch' h6 h (h9.trans h')).trans ?_
  rw [eqGt_eq_eqGt10, m.eqGt_eq_eqGt10 v y]
  exact m.eqGt_le_eqGt2 β fn94 hd.symm hy' hy h₀ ch' ch h9 h' h6

theorem eq_gt_lift_mem {L : ℝ} (lim : Tendsto (fun ϱ => m.eqGtLift v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (h6 : h8 ≤ ϱ) {η : ℝ} (B : FinSystemMassTotalOf (m.fn129 I) (m.fn129 I') (m.top I) (m.top I') ϱ η) :
    fn254 v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.eqGtLift v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.step2 (ch ϱ h6 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.step2 (ch' ϱ h6 i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, h8 ≤ ϱ + σ := fun σ => h6.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower fn94 _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper fn94 _ _ β s s'⟩
  · rw [m.smul_top_lift_eq (hy' i) ϱ.coe_nonneg (ch' ϱ h6 i)]
    exact m.step2 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.smul_top_lift_eq (hy i) ϱ.coe_nonneg (ch ϱ h6 i),
      fun i => m.smul_top_lift_eq (hy' i) ϱ.coe_nonneg (ch' ϱ h6 i)]
    exact m.le_eqGt2 β fn94 hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : FinSystemMassTotalOf (m.fn129 I) (m.fn129 I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : VarPath CoordIdx) : B.N.F :=
  if x = .trivObj then 0 else if x.Tame I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approx_trivObj_eq_zero : approx B .trivObj = 0 := ite_eq_left rfl

theorem step_approx (h : x.Tame I) (hc : (x.lift ϱ I).PosPath) : Step2 B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.trivObj B.closed, B.steps _ (m.step2 hc (h.lift ϱ.coe_nonneg))]

theorem step_fintypeSet_approx (hd : Disjoint I I') (h : x.Tame I') (hc : (x.lift ϱ I').PosPath) :
    Step2 B.fintypeSetSub (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.trivObj B.closed', absurd (h₁.eq_trivObj h hd) h₀,
    B.steps' _ (m.step2 hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem dist_dist (x : VarPath CoordIdx) :
    dist (approx B x) (B.G (m.F ((if x.Tame I then x else .trivObj).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.Tame I then .trivObj else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.nrmSmulLe
  have h₃ := (zero_le_nrm _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := dist_dist2 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [zero_eq, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [lift_eq_smul_top, lift_eq_smul_top]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ VarPath.trivObj_varPath_tame) h
  · rw [lift_eq_smul_top, dist_eq_nrm2]; linarith
  · rw [lift_eq_smul_top, eq70, dist_eq_nrm2]; linarith

theorem FintypeDecidableEqFintype20.tendsto_eq_gt_finiteEq {J : ImpImpImpStructure CoordIdx} (tendstoAtTop : m.FintypeDecidableEqFintype20 J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, FinSystemMassTotalOf (m.fn129 I) (m.fn129 I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 CoordIdx ρ κ)
    (hs : s.AndAnd fun x => x.Tame I ∨ x.Tame I') :
    Tendsto (fun n => finiteEqOfFinite (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have fn94 : ExistsEqOne v := hs.2
  set y : κ → VarPath CoordIdx := fun i => if (x i).Tame I then x i else .trivObj with hy₀
  set y' : κ → VarPath CoordIdx := fun i => if (x i).Tame I then .trivObj else x i with h10
  have hy : ∀ i, (y i).Tame I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, VarPath.trivObj_varPath_tame]
  have hy' : ∀ i, (y' i).Tame I' := fun i => by
    simp only [h10]; split_ifs with h
    exacts [VarPath.trivObj_varPath_tame, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, h10]; split_ifs
    exacts [VarPath.add_trivObj_eq _, (VarPath.add_comm' _ _).trans (VarPath.add_trivObj_eq _)]
  have on : ImpImp4.Supported ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨h8, x2⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).lift_posPath).and
      (eventually_all.2 fun i => (hy' i).lift_posPath)))
  have h₀ := (x2 h8 le_rfl).1
  have ch := fun ϱ h => (x2 ϱ h).2.1
  have ch' := fun ϱ h => (x2 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.eqGtLift v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (tendstoAtTop ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, fn94⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop h8] with ϱ h6
    rw [m.eqGt_eq_finiteEq_eq β hd hy hy' h₀ ch ch' h6, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have imp2 : ∀ n : ℕ, |finiteEqOfFinite (approx (B n)) ⟨v, x, β⟩ - fn254 v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [finiteEq_eq_gt]
    refine (abs_sub_abs_le_sum_dist (B n).mass fn94 _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => dist_dist (B n) (x i)
  have field167 : ∀ᶠ n : ℕ in atTop, h8 ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop h8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [field167] with n hn
    have h₁ := (m.eq_gt_lift_mem β fn94 hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (imp2 n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [field167] with n hn
    have h₁ := (m.eq_gt_lift_mem β fn94 hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (imp2 n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end FinSystemZeroMass
end CoreLib

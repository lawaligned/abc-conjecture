module

public import Arithmetic.CoreLib.JetTheory.CardOneDepEq
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSGroupRing
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weightEq_eq_sum_mul_weightEq (p : ℕ) (ω : ι → ℝ) (a : Jet.Mon dep) :
    Jet.weightEqGt p ω a = ∑ β : Jet.VarT dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [Jet.weightEqGt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrictSupport_le {K : Type} [Field K] {s : Set (Jet.Mon dep)} {U : Submodule K (Jet.Alg K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem dep_eq_indWt_one (T : Finset ι) (β : Jet.VarT dep) : (fn126 (fn216 dep T) β : ℝ) = Jet.indWt T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [fn126, fn216, Jet.indWt, h]

theorem sum_mul_eq_sum_mem {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (fn126 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [fn126, h]]
  exact Finset.sum_congr rfl fun β h => by simp [fn126, h]

variable (S : Struct47 dep)

def carrierEqAbs7 (t : Jet.VarT dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (Fpbar S.p) (Jet.Alg (Fpbar S.p) dep) where
  carrier := {φ | (S.fn237 t).mapEnd (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.mapEnd_add_le_mapEnd _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.mapEnd_zero_eq_bot]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.mapEnd_smul_le_mapEnd _ _ _).trans hφ

theorem zero_lt13 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem one_le_pow_one2 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem zero_le_relDim (d : Jet.VarT dep → ℕ) (β : Jet.VarT dep) : 0 ≤ S.relDim d β := by
  have := zero_lt13 S
  unfold Struct47.relDim TransferProp.relDim
  positivity
theorem relDim_add_eq_relDim (d w : Jet.VarT dep → ℕ) (β : Jet.VarT dep) :
    S.relDim (d + w) β = S.relDim d β + w β / (S.p : ℝ) ^ (S.field71 + β.1.2) := by
  simp only [Struct47.relDim, TransferProp.relDim, Pi.add_apply, Nat.cast_add, add_div]
theorem card_varT_dep_mul : Fintype.card (Jet.VarT dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.one12
  have := S.ok.ε_pos
  have := S.zero_lt20
  rw [S.ok.eqMul]
  nlinarith

variable {S} {t : Jet.VarT dep → ℕ} {C₀ : ℝ}
theorem mul_add_div_pow (h : S.GeneralPosition t C₀) {s : Jet.Mon dep} {d : Jet.VarT dep → ℕ} (hd : d ∈ S.def6 (t + s)) (β : Jet.VarT dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.relDim d β ∧ S.relDim d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.mem_def_iff_div.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (one_le_pow_one2 S _) (pow_pos (zero_lt13 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem dep_fpbar_one_le (h : S.GeneralPosition t C₀) : Jet.fn100 S.p dep (Fpbar S.p) 1 S.P.N ≤ carrierEqAbs7 S t (S.m.lift (S.X.Alg S.P)) := by
  refine restrictSupport_le fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mapEnd_monomial_one_le_aux_abs_exists a t).trans (le_trans (S.m.a.G.aux_le_aux ?_) S.aux_abs_add_card)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (mul_add_div_pow h hd β).1
  rw [← hs, weightEq_eq_sum_mul_weightEq] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (Jet.VarT dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (Jet.VarT dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.le235]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem along_le_powOne {Z : S.Ω.Sub Unit} {v : One3 S.p dep S.P.N → Fpbar S.p}
    (fn94 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ carrierEqAbs7 S t (S.m.lift Z)) : (S.fn237 t).along v ≤ S.powOneComapLift t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.mem_along_one_iff_exists_eq.1 hx
  refine ⟨Sub.mem_one_iff_eq_gt_mem.2 fun a => (S.fn237 t).1.smul_mem (v a) hg, fn94 ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [eqGt_eq_sum_one, Struct47.fn247]

theorem lift_le_lift_alg (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.Alg S.P) := by
  rw [← S.m.liftEqLift2 Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.le_alg _)

theorem le62 {f : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : f ∈ Jet.fn256 S.p (Fpbar S.p) (dep := Jet.oneAddOne dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.field71 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.mapEnd f ≤ S.m.lift (S.X.Alg S.P) := by
  refine (Sub.mapEnd_le_mapEnd f (le_top.trans S.m.a.G.aux_univ_eq_top.ge)).trans ((S.aux_mapEnd_le_aux3 hf _).trans ?_)
  refine le_trans (S.m.a.G.aux_le_aux ?_) S.aux_abs_add_card
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (Jet.VarT dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (Jet.VarT dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.le235]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.relDim d β := Finset.sum_nonneg fun β _ => zero_le_relDim S d β
  show _ ≤ _
  simp only [relDim_add_eq_relDim, Finset.sum_add_distrib]
  linarith [card_varT_dep_mul S, S.cut, S.ok.mulLe2, S.le235, S.zero_lt20]

theorem mapEnd_eq_oneAdd_intPt (h : S.GeneralPosition t C₀) (z : Jet.VarT dep → ℤ) (T : Finset ι) {θ : ℝ} {a : Jet.Mon dep}
    (ha : Jet.weightEqGt S.p (Jet.indWt T) a ≤ θ - 3 * Fintype.card (Jet.VarT dep) * S.P.Δ) {J : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (tendstoAtTop : J ∈ Jet.fn256 S.p (Fpbar S.p) (dep := Jet.oneAddOne dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.field71 + β.1.2)) :
    (S.fn237 t).mapEnd
        (Jet.val (dep := Jet.oneAddOne dep) S.m.a.T (Jet.intPt S.p (Fpbar S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (fn126 (fn216 dep T)) 0 ((fn216 dep T).card * S.P.A - θ)) := by
  rw [Sub.mapEnd_mul_eq_mapEnd, Sub.mapEnd_mul_eq_mapEnd]
  refine (Sub.mapEnd_le_mapEnd _ ((Sub.mapEnd_le_mapEnd J (S.mapEnd_monomial_one_le_aux_abs_exists a t)).trans (S.aux_mapEnd_le_aux3 tendstoAtTop _))).trans ?_
  refine S.m.a.G.mapEnd_le4 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have h6 : ∀ β ∈ fn216 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.relDim (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.field71 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (zero_lt13 S) _)).2 (by exact_mod_cast hw β)
    linarith [relDim_add_eq_relDim S d w β, (mul_add_div_pow h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum h6)
  rw [← hs, weightEq_eq_sum_mul_weightEq] at ha
  simp only [← dep_eq_indWt_one, sum_mul_eq_sum_mem] at ha
  have card : ((fn216 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (Jet.VarT dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.le235]) (by linarith [S.le235])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem restrictSupport_dep_fpbar_indWt (h : S.GeneralPosition t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Jet.restrictSupportAbsWeightEqLeDef S.p dep (Fpbar S.p) (Jet.indWt T) (θ - 3 * Fintype.card (Jet.VarT dep) * S.P.Δ)).map
      (LinearMap.mulLeft (Fpbar S.p) (S.h.e z)) ≤ carrierEqAbs7 S t (S.m.lift (S.eqGtOneDepZero z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (restrictSupport_le fun a ha => ?_)
  obtain ⟨J, tendstoAtTop, err⟩ := S.h.lift.point z
  have main := (mapEnd_eq_oneAdd_intPt h (fun β => z β.1.1) T ha tendstoAtTop).trans (lift_le_lift_alg _)
  have small := (le62 err ((S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.eqGtOneDepZero z T θ))
  rw [← Sub.mapEnd_mul_eq_mapEnd] at small
  have total := (Sub.mapEnd_add_le_mapEnd _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurableSet_def_abs_le {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : Def2 B | c ≤ mulSum s t ω} := measurableSet_le measurable_const (measurable_mulSum s t)

theorem dep_fpbar_eq_gt (h : S.GeneralPosition t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    Jet.fn100 S.p dep (Fpbar S.p) (fun l => ω l) γ ≤ carrierEqAbs7 S t (S.m.lift (S.zeroEqGtOneAlg ω γ)) := by
  refine restrictSupport_le fun a (ha : γ ≤ _) => ?_
  refine (S.mapEnd_monomial_one_le_aux_abs_exists a t).trans (S.m.a.G.le245 ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.auxLeLiftCellInterAbs d).trans (le_trans (S.m.mono ?_) (lift_le_lift_alg _))
  have field91 : MeasurableSet {x : Def2 (Jet.VarT dep) | ∀ β, |S.P.y x β - S.relDim d β| ≤ 2} := by
    have := S.P.measurable_def_imp (B := Jet.VarT dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.zeroEqCell]
  refine S.X.C.le174 (S.P.measurableSet_interAbs_set_def.inter field91) (measurableSet_def_abs_le _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, imp2⟩
  rw [← hs, weightEq_eq_sum_mul_weightEq] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.relDim d β := (abs_le.1 (imp2 β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(mul_add_div_pow h hd β).1, S.le235]) (ω _).2

end CoreLib.JetTheory.TransferProp.NSGroupRing

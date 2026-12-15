module

public import Arithmetic.CoreLib.NSAbsFinEq.InnerEqInner

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib
open MetricCone

namespace Place2
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏)

theorem continuous11 : Continuous v.eq55 :=
  (LipschitzWith.mk_one fun y y' => (v.of_dist_le y y').1.trans (RFiltration.dist_average_le_dist_average v.totalOf_eq_one y y')).continuous

theorem aux429 (y y' : RFiltration 𝔏) {n} (hn : v.fn269 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n PosPath.o := by
  have h := (v.of_dist_le y y').2.2.2.2 n PosPath.o hn v.eq_zero109
  rw [v.eq_zero91, v.eq_zero91, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (RFiltration.dist_average_le_dist_average v.totalOf_eq_one y y') dist_nonneg)

theorem continuous_eq_gt2 {n} (hn : v.fn269 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n PosPath.o) fun y y' =>
    (v.aux429 y y' hn).trans_eq (mul_comm _ _)).continuous
end Place2

namespace NSAbsFinEq.ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {u : ℕ → ℕ} (P : S.d.ValLatticePlace2Cls R.U u S.lam)

abbrev MemAbsEqZero : Type := {n ∈ P.v.B | P.v.fn269 n = 0}

theorem one_mem_abs_eq (g : ProjectiveVarieties) (n : MemAbsEqZero P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.fn269 n = 0} :=
  ⟨P.mem3 g _ n.2.1, (P.eq76 g _).trans n.2.2⟩

instance : MulAction ProjectiveVarieties (MemAbsEqZero P) where
  smul g n := ⟨P.mv g n.1, one_mem_abs_eq P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarieties (MemAbsEqZero P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def eqGtOneFieldEq (ι : S.X → RFiltration P.𝔏) : S.MetricSpaceConvexityMulAction :=
  haveI := P.v.isClosedConvex_abs_eq.convexity2
  { B := MemAbsEqZero P
    ν := fun x => ⟨P.v.eq55 (ι x), P.v.mem6 _, (P.v.of_dist_le (ι x) (ι x)).2.1⟩
    field5 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → RFiltration P.𝔏} (h : Inner_EqInner_ ι) (average2 : ∀ x, (ι x).average2 = ι x)
  (val : ∀ (x : S.X) c y, S.Struct41 y x.1 → S.A.Mul2 S.lam c y → ι x = P.cls y)

include h average2 val in
theorem eqGt_struct : (eqGtOneFieldEq P ι).Struct52 := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.dist_eq_dist12).continuous
  have base : ((eqGtOneFieldEq P ι).ν 0).1 = PosPath.o := by
    change P.v.eq55 (ι 0) = PosPath.o
    rw [h.trivObj, P.v.zero_eq15]
  have h6 : ∀ (g : ProjectiveVarieties) (x : S.X) c y, S.Struct41 y x.1 → S.A.Mul2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toFieldSystem.eqEq9 (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.eqEq9 g).1 (NSIntegralIn.mul_eq_gt_eqEq sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine eq185 (f := fun x => P.v.eq55 (ι (g • x))) (g := fun x => P.mv g (P.v.eq55 (ι x)))
      (P.v.continuous11.comp (cont.comp (isometry_eq_gt_smul g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous11.comp cont)) (fun x c y hy sl => ?_) x
    rw [h6 g x c y hy sl, val x c y hy sl, P.impRenamingGroupCoordIdx c y g sl]
  · exact (P.v.of_dist_le (ι x) (ι y)).1.trans_eq (by rw [average2, average2, h.dist_eq_dist12])
  · change dist (P.v.eq55 (ι x)) ((eqGtOneFieldEq P ι).ν 0).1 = _
    rw [base, P.v.dist_eq_nrm_average, average2, h.nrm]
  · have := P.v.memIcc (ι x) p.1 q.1 t ht
    rwa [← P.v.isClosedConvex_abs_eq.eq_geodPt_eq_geodPt p q ht] at this
  · change P.v.b (ι x) ((eqGtOneFieldEq P ι).ν 0).1 = 0
    rw [base, P.v.eq_zero91]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.smulEq t 0, RFiltration.aux_zero_eq2]
  · refine eq185 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_eq_gt2 (g • p).2.2).comp (cont.comp (isometry_eq_gt_smul g).continuous))
      ((P.v.continuous_eq_gt2 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [h6 g x c y hy sl, val x c y hy sl, P.field154 c y g _ sl]
  · have := (P.v.of_dist_le (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [average2, average2, h.dist_eq_dist12] at this
    exact (le_abs_self _).trans this
  · have := (P.v.dist_pow_le_dist_of_inner__average (ι x) (ι z)).1
    rwa [average2, average2, h.inner_] at this
  · have := (P.v.dist_pow_le_dist_of_inner__average (ι x) (ι x)).2 p.1 p.2.2
    rwa [average2, h.nrm, ← base] at this

include h val in
theorem impGe_eqGt : ImpGeZeroStructOne u (eqGtOneFieldEq P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, fn225, sl, e⟩ := hy.struct_and_integralIn_and (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', elimEqGtElimEq, sl', e'⟩ := hy'.struct_and_integralIn_and (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.impGeZero ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, fn225 i, elimEqGtElimEq i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.eq55 (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.struct_and_integralIn_and (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.struct_and_integralIn_and (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.mulLamImp c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end NSAbsFinEq.ImpImp5

end CoreLib

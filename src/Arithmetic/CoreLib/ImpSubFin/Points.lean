module

public import Arithmetic.CoreLib.ImpSubFin.MapSubUnitEq
public import Arithmetic.CoreLib.Place.OfDistLe
import Arithmetic.CoreLib.ImpSubFin.TendstoEqGtLog
import Arithmetic.CoreLib.ImpSubFin.PullbackFromColsBot
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe} {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)

theorem memAnd_aux_and_tendsto (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Struct70 (S J)) :
    R.C.MemAndLe (R.U (aux36 S h)) ∧ Tendsto (fun J => FinSystem.dimOf (S J)) σ.𝒰 (𝓝 (R.C.fn262 (R.U (aux36 S h)))) :=
  ⟨memAnd_aux R h, aux_eq_gt_dimOf R h ▸ tendsto_eq_gt_dimOf_eq_gt_dimOf S⟩
theorem aux_le_aux5 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) (h' : ∀ J, A.Struct70 (S' J))
    (e : Tendsto (fun J => ModularVal.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (aux36 S h) ≤ R.U (aux36 S' h') :=
  (aux_eq_gt_eq_gt_struct_eq R h h' e).ge.trans (R.mono (aux_impSub_le_aux _ _ fun _ => inf_le_right))
theorem eq481 {l : ImpSubFin A σ} (h : l.ExistsSubLe) (l' : ImpSubFin A σ) :
    ∃ l'' : ImpSubFin A σ, l''.ExistsSubLe ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨eqGtEqGt2 l l', h.mono (le_eqGt3 l l'), eqGt_eq3 R l l'⟩
theorem and_eq3 {l l' : ImpSubFin A σ} (h : l.ExistsSubLe) (h' : l'.ExistsSubLe) :
    ∃ l'' : ImpSubFin A σ, l''.ExistsSubLe ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨aux28 l l', h.aux28 h', aux_eq2 R h h'⟩
theorem ExistsSubLe.fn210 {l : ImpSubFin A σ} (h : l.ExistsSubLe) (ϑ : ℝ) : (fn210 ϑ l).ExistsSubLe := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (le273 o (by linarith)).trans ((add_add (-φ) ϑ o).2.trans (monotone2 ϑ hφ))⟩
theorem ExistsSubLe.eqEq9 {l : ImpSubFin A σ} (h : l.ExistsSubLe) (g : ℕ → RenamingGroup CoordIdx) : (eqEq9 g l).ExistsSubLe := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, eq78 (A := A) (σ := σ) g ▸ eqEq_le_eqEq g hφ⟩

def points2 : Set R.C.X := {x | ∃ l : ImpSubFin A σ, l.ExistsSubLe ∧ x.pt.1 = R.U l}
private theorem predPred : R.C.Pred {n | ∃ l : ImpSubFin A σ, l.ExistsSubLe ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (eq481 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (and_eq3 R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  powerOf := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.fn210 (-ϑ), (neg_neg ϑ ▸ R.eqPowerOfSub (-ϑ) l :).symm⟩
  ne := ⟨_, o, impSub_existsSub, rfl⟩
theorem isClosedConvex_closure_points2 : IsClosedConvex (closure (points2 R)) := (predPred R).isClosedConvex_closure_abs_one
theorem mem_closure_mem_abs_one_mem_abs {x : R.C.X} (hx : x ∈ closure (points2 R)) (h0 : R.C.toSubUnitFintype.fn269 x.pt.1 = 0) :
    x ∈ closure {x' ∈ points2 R | R.C.toSubUnitFintype.fn269 x'.pt.1 = 0} :=
  (predPred R).mem_closure_mem_abs_one_mem_abs hx h0

variable {𝔏 : Type} [ValLattice 𝔏] (𝔘 : ValLattice.Struct29 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem totalOf_eq_one2 : totalOf 𝔏 = 1 := by
  rw [totalOf, ← 𝔘.top_eq_top]
  exact tendsto_nhds_unique (𝔘.tendsto_eq_gt4 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem sub_unit_struct_and (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.Struct70 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word imp2 using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (ModularVal.eq345 (tendsto_nhds_unique (𝔘.tendsto_eq_gt_spread6 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => ModularVal.zero_le_spread2 _ _) (fun J => (imp2 J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem eq425 : ∃ inclOf : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.MemAndLe (inclOf S)) ∧ (∀ S, R.C.fn262 (inclOf S) = val S) ∧
    ∀ S (h : ∀ J, A.Struct70 (S J)), inclOf (𝔘.cls S) = R.U (aux36 S h) := by
  choose rep word cls using sub_unit_struct_and 𝔘
  refine ⟨⟨fun S => R.U (aux36 (rep S) (word S)), fun S S' le => ?_⟩, fun S => (memAnd_aux_and_tendsto R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact aux_le_aux5 R _ _ (𝔘.cls_le_cls_iff.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (memAnd_aux_and_tendsto R _ (word S)).2 (𝔘.tendsto_eq_gt4 (rep S))).trans (congrArg val (cls S))
  · exact aux_le_aux5 R _ _ (𝔘.cls_le_cls_iff.1 (cls _).le)
  · exact aux_le_aux5 R _ _ (𝔘.cls_le_cls_iff.1 (cls _).ge)
def eqInclChoose_specOne : Place2 𝔏 := Place2.eqInclOfEq R.C (totalOf_eq_one2 𝔘) (eq425 R 𝔘).choose (eq425 R 𝔘).choose_spec.1
  (eq425 R 𝔘).choose_spec.2.1
private theorem powerOf_sub_eqIncl_inclOf (β : ℝ) (S : 𝔏) : ∃ l, R.C.powerOf (-β) ((eqInclChoose_specOne R 𝔘).inclOf S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := sub_unit_struct_and 𝔘 S
  exact ⟨fn210 β (aux36 S h), (congrArg (R.C.powerOf (-β)) ((eq425 R 𝔘).choose_spec.2.2 S h)).trans (R.eqPowerOfSub β _).symm⟩
private theorem eqIncl_rFiltration_mem_closure {y : RFiltration 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.Eq5 r) :
    (eqInclChoose_specOne R 𝔘).rFiltrationImp y ∈ closure (points2 R) := by
  have lub := (eqInclChoose_specOne R 𝔘).rFiltrationRangeStep y hy
  have low : R.U (fn210 (-r) o) ≤ ((eqInclChoose_specOne R 𝔘).rFiltrationImp y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, Place2.inclOf_top_eq]
    exact (R.eqPowerOfSub (-r) o).trans (congrArg _ R.eq72)
  refine (predPred R).mem_closure_mem (φ := r) (lub.2 ?_) ⟨_, ⟨_, impSub_existsSub.fn210 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (eqInclChoose_specOne R 𝔘).pure (y.step β)
      exact ((Closed2.powerOf_le_powerOf_iff _ pure.1 Closed2.mem_unit4).2 (pure.2.1.trans_eq (Closed2.pow_unit_eq2 _))).trans
        (Closed2.powerOf_le_powerOf2 (neg_le_neg h) Closed2.mem_unit4)
    · simp only [hr.high _ h, Place2.inclOf_bot_eq_bot, Closed2.powerOf_bot_sub_eq_bot]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := powerOf_sub_eqIncl_inclOf R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := eq481 R (impSub_existsSub.fn210 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem eqIncl_rFiltration_mem_closure_points2 (y : RFiltration 𝔏) : (eqInclChoose_specOne R 𝔘).rFiltrationImp y ∈ closure (points2 R) := by
  have dense : y ∈ closure {y : RFiltration 𝔏 | (eqInclChoose_specOne R 𝔘).rFiltrationImp y ∈ closure (points2 R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, imp2⟩ := y.range_step_finite_and hε
      ⟨y', eqIncl_rFiltration_mem_closure R 𝔘 fin hr, imp2⟩
  exact (isClosed_closure.preimage (eqInclChoose_specOne R 𝔘).continuous2).closure_subset dense
def fam : Place2 𝔏 :=
  { eqInclChoose_specOne R 𝔘 with
    B := closure (points2 R), isClosedConvex := isClosedConvex_closure_points2 R, mem5 := eqIncl_rFiltration_mem_closure_points2 R 𝔘 }
theorem fam_inclOf_cls_eq (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Struct70 (S J)) : (fam R 𝔘).inclOf (𝔘.cls S) = R.U (aux36 S h) :=
  (eq425 R 𝔘).choose_spec.2.2 S h

private theorem cls_eq_cls_eq (g : ℕ → RenamingGroup CoordIdx) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have dimOf : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.fintypeSubDimOf (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.eq491 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [dimOf, dimOf, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.clsEqGt2, dimOf]
  · rw [← 𝔘.top_eq_top, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_top_eq_top)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_eq_app _ _)

theorem cls_eq_cls_eq_gt_app_unit (a : R.C.SysAction (ℕ → RenamingGroup CoordIdx)) (ha : ∀ g l, a.app g (R.U l) = R.U (eqEq9 g l)) (g : ℕ → RenamingGroup CoordIdx) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : RFiltration 𝔏 → RFiltration 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (fam R 𝔘).eq55 (γ y) = a.appOneTheoremOne g ((fam R 𝔘).eq55 y) ∧
        (fam R 𝔘).b (γ y) (a.appOneTheoremOne g n) = (fam R 𝔘).b y n := by
  obtain ⟨γ₀, cls, fn94, ht, hi⟩ := cls_eq_cls_eq 𝔘 g
  have iso : Isometry (RFiltration.pushforward γ₀ fn94 ht) := .of_dist_eq (RFiltration.dist_pushforward_eq_dist2 γ₀ fn94 ht hi)
  have inclOf : ∀ S, (fam R 𝔘).inclOf (γ₀ S) = a.app g ((fam R 𝔘).inclOf S) := fun S => by
    obtain ⟨S, h, rfl⟩ := sub_unit_struct_and 𝔘 S
    rw [cls, fam_inclOf_cls_eq R 𝔘 S h, fam_inclOf_cls_eq R 𝔘 _ fun J => struct_app _ (h J), ha, eqEq_aux_impSub_eq]
  refine ⟨γ₀, RFiltration.pushforward γ₀ fn94 ht, cls, fun _ _ => rfl, iso, (fam R 𝔘).eq_and_eq12 _ (a.isometry_appOne g) _
    iso.continuous (RFiltration.pushforward_smul_eq_smul γ₀ fn94 ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [RFiltration.average2, RFiltration.average2, RFiltration.pushforward_average_eq_average]
    rfl
  · have lub := (fam R 𝔘).rFiltrationRangeStep (RFiltration.pushforward γ₀ fn94 ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [RFiltration.pushforward_step_eq_step, inclOf] at lub
    refine PosPath.ext (Subtype.ext (a.eq_app g (fun β => R.C.fintypeMemPowerOf _ _ ((fam R 𝔘).pure _).1)
      (R.C.fintypeLe _ ((fam R 𝔘).rFiltrationImp y).pt.2) (R.C.fintypeLe _ ((fam R 𝔘).rFiltrationImp _).pt.2) ((fam R 𝔘).rFiltrationRangeStep y hy) ?_))
    simp only [a.powerOf g _ _ ((fam R 𝔘).pure _).1]
    exact lub
theorem appOne_mem_closure_points2 (a : R.C.SysAction (ℕ → RenamingGroup CoordIdx)) (ha : ∀ g l, a.app g (R.U l) = R.U (eqEq9 g l)) (g : ℕ → RenamingGroup CoordIdx)
    {x : R.C.X} (hx : x ∈ closure (points2 R)) : a.appOneTheoremOne g x ∈ closure (points2 R) :=
  map_mem_closure (a.isometry_appOne g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨eqEq9 g l, h.eqEq9 g, (congrArg (a.app g) e).trans (ha g l)⟩

end ImpSubFin
end CoreLib

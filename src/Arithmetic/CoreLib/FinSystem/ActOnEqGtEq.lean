module

public import Arithmetic.CoreLib.FinSystem.MapEndLeOfExistsSet
public import Arithmetic.CoreLib.FinSystem.AppEqOneMapSupEq
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports
public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.mapEnd_le_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  Submodule.map_mono h

def Sub.Pred (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem actOn_eq_gt_eq (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    actOn M.W t (fun i => f (x i)) = fun k => f (actOn M.W t x k) := by
  funext k
  simp [actOn_eq_sum_smul]

theorem Struct70.predPred {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.Pred f) {S : M.Sub ι}
    (hS : Struct70 𝒰 ι S) : S.Pred f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.mem_bot_sub_one_iff_eq_zero.1 hx, Sub.mem_bot_sub_one_iff_eq_zero]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_one_iff_exists_mem_one_exists.1 hx
    exact Sub.mem_one_iff_exists_mem_one_exists.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, actOn_eq_gt_eq f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.mem_pullback_one_iff_actOn_mem_one, actOn_eq_gt_eq]
    exact a _ hx

theorem Sub.eq_mapEnd_top_mapEnd {e : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.mapEnd e ⊤) ⊔ (S ⊓ Sub.mapEnd (1 - e) ⊤) ↔ S.Pred e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.mem_one_iff_exists_mem_one_exists.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.mem_one_iff_exists_mem_one_exists.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end LatticeSystem

namespace FinSystem
open MetricCone LatticeSystem
variable {R : Type} [CommRing R] {M N : FinSystem.{u} R} {ι : Type} [Fintype ι]

theorem dimOf_mapEnd_sub_unit {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    dimOf (S.mapEnd f : M.Sub Unit) = dimOf S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.pullback (selMat R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.mem_pullback_selMat_one
  have left : G.map (selMat R Sum.inl) = S := Sub.ext fun y => Sub.mem_map_selMat_one.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selMat R Sum.inr) = S.mapEnd f := Sub.ext fun y => Sub.mem_map_selMat_one.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have h6 : G ⊓ Sub.pullback (selMat R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.mem_bot_sub_one_iff_eq_zero.1 (Sub.mem_pullback_selMat_one.1 hx.2)) ())
  have h8 : G ⊓ Sub.pullback (selMat R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.mem_bot_sub_one_iff_eq_zero.1 (Sub.mem_pullback_selMat_one.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := dimOf_eq_dimOf_map (selMat R Sum.inl) G
  have h₂ := dimOf_eq_dimOf_map (selMat R Sum.inr) G
  rw [left, h6] at h₁
  rw [right, h8] at h₂
  linarith

theorem isometry_and_eq_iff {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).Pred f.1 := by
  have top : Sub.mapEnd f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.mapEnd f (A ⊓ B) = A.mapEnd f ⊓ B.mapEnd f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.mapEnd f, fun _ _ => Sub.mapEnd_le_mapEnd f⟩
  refine ⟨RFiltration.pushforward F (dimOf_mapEnd_sub_unit hf.1) top, Isometry.of_dist_eq (RFiltration.dist_pushforward_eq_dist2 F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine RFiltration.ext (funext fun a => eq282 ?_ (dimOf_mapEnd_sub_unit hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section exists2
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem mem_exists3 {S : M.Sub ι} (h : Struct70 𝒰 ι S) : S ∈ M.exists2 𝒰 ι := fun ε hε => ⟨S, h, by rwa [ModularVal.spread_eq_zero]⟩

theorem mem_exists {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.exists2 𝒰 ι, ModularVal.spread S T < ε) : S ∈ M.exists2 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [ModularVal.le_add18 S T B]⟩

theorem aux333 (h : 𝒰 ⊆ 𝒰') : M.exists2 𝒰 ι ⊆ M.exists2 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : ∀ S : M.Sub ι, dimOf (M := N) (φ.app ι S) = dimOf S)
include hφ

theorem spread_eq_sub_app (S T : M.Sub ι) : ModularVal.spread (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ ModularVal.spread S T :=
  ModularVal.spread_le_spread5 (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem app_mem_exists (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.exists2 𝒰 ι) : φ.app ι S ∈ N.exists2 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.fn212 (fun U hU => .gen (h U hU)) hB.1, (spread_eq_sub_app hφ S B).trans_lt hB.2⟩
end exists2

theorem app_eq4 {𝒰 : Set (M.Sub Unit)} {φ : M.toLatticeSystem.Hom M.toLatticeSystem} (hφ : ∀ S : M.Sub ι, dimOf (φ.app ι S) = dimOf S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.exists2 𝒰 ι) : φ.app ι S = S := by
  refine ModularVal.eq345 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ModularVal.zero_le_spread2 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.app_eq_app6 (ψ := Hom.fn177 _) h hB
  have h₁ := spread_eq_sub_app hφ S B
  have h₂ := ModularVal.le_add18 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [ModularVal.spread_eq_spread2 B S] at h₂
  linarith

section Pred64
variable {x x' : M.F} (h : RFiltration.Opposite x x') (hm : x.average = 0)
include h hm

theorem pred_mem : ∃ E : Set M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, RFiltration.Pred37 x x' S ↔ ∀ e ∈ E, S.Pred e.1 := by
  choose e he h₁ h₂ using mul_eq_and_eq h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [eq_pred_iff h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.eq_mapEnd_top_mapEnd (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.eq_mapEnd_top_mapEnd (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem pred31 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, RFiltration.Pred37 x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.exists2 𝒰 Unit) : RFiltration.Pred37 x x' S := by
  obtain ⟨E, -, hE⟩ := pred_mem h hm
  refine (isClosed_abs_struct x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨RFiltration.indic B, (hE B).2 fun e he => hB.predPred fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← RFiltration.dist_indic_pow_eq_spread] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end Pred64

theorem pred_proj_abs_struct {K : Type} [Field K] {M : FinSystem.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : RFiltration.Opposite n n') (hn : n.average = 0) (hm : RFiltration.Opposite m m') (km : RFiltration.Pred64 n n' m) (p3 : RFiltration.Pred64 n n' m')
    (p4 : RFiltration.Pred64 n n' y) : RFiltration.Pred64 n n' (Convexity.proj {z | Struct39 m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := pred_mem h hn
  refine fun a => (hE _).2 fun e he => ?_
  have h6 : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, h6] <;> match_scalars <;> field_simp <;> ring
  have predPred : ∀ S : M.Sub Unit, S.Pred f.1 ↔ S.Pred e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := isometry_and_eq_iff bij
  have aux25 : ∀ z, RFiltration.Pred64 n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (predPred _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := aux25 0 ((h.eq_pred_iff 0).2 (struct_zero3 n n'))
  have cc := isClosedConvex_abs_struct hm
  have hp : Struct39 m m' (Convexity.proj {z | Struct39 m m' z} y) := Convexity.proj_mem cc y
  refine (predPred _).1 ((fix _).1 (Convexity.eq_proj cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, Struct39, ← aux25 m km, ← aux25 m' p3, inner__eq_inner_7 iso zero, inner__eq_inner_7 iso zero, aux25 m km,
      aux25 m' p3]
  · nth_rw 1 [← aux25 y p4]
    exact (iso.dist_eq _ _).le
end FinSystem

end CoreLib

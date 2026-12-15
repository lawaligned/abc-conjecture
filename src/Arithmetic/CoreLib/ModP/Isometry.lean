module

public import Arithmetic.CoreLib.ModP.CombFintypeImp
import Arithmetic.CoreLib.ModP.ExistsEqUniv
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

structure Core {K : Type} [Field K] (W : FieldSystem K) where
  W' : FieldSystem K
  dense : W'.IsDense
  φ : W'.M.toLatticeSystem.Hom W.M.toLatticeSystem
  dimOf : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), FinSystem.dimOf (M := W.M) (φ.app ι S) = FinSystem.dimOf S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.exists2 W.fn143 ι
  F : ∀ x : VarPath CoordIdx, x.IsTame → FinSystem.fn101 φ (dimOf Unit) (W'.F x) = W.F x
  g : ∀ (g : Ren) (y : W'.M.F), FinSystem.fn101 φ (dimOf Unit) (g • y) = g • FinSystem.fn101 φ (dimOf Unit) y
attribute [instance] Core.dense

theorem nonempty_core {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : FieldSystem K) : Nonempty (Core W) := by
  obtain ⟨b, range⟩ := aux467 W
  exact ⟨{ W' := b.eqEq22
           dense := ⟨fun ι _ => b.exists_eq_univ fun S => (range ι).le ⟨S, rfl⟩, hK⟩
           φ := b.φ
           dimOf := b.pred5
           range := fun ι _ S => by rw [← range]; rfl
           F := b.map_F
           g := b.pred_unit_smul_eq }⟩

namespace Core
section Field
variable {K : Type} [Field K] {W : FieldSystem K} (c : Core W) {Γ : Type}
def fn271 (y : c.W'.M.F) : W.M.F := FinSystem.fn101 c.φ (c.dimOf Unit) y
theorem isometry3 : Isometry c.fn271 := FinSystem.isometry4 _ _
theorem eq539 (x y : c.W'.M.F) : c.fn271 (x ⊞₂ y) = c.fn271 x ⊞₂ c.fn271 y := FinSystem.eq551 _ _ x y
theorem smul_eq_smul43 (t : ℝ≥0) (x : c.W'.M.F) : c.fn271 (t • x) = t • c.fn271 x := FinSystem.smul_eq_smul42 _ _ t x
theorem zero_eq_zero30 : c.fn271 0 = 0 := FinSystem.zero_eq_zero29 _ _
theorem inner__eq_inner__and (x y : c.W'.M.F) : inner_ (c.fn271 x) (c.fn271 y) = inner_ x y ∧ nrm (c.fn271 x) = nrm x :=
  ⟨FinSystem.inner__eq_inner_14 _ _ x y, by rw [nrm, ← c.zero_eq_zero30, c.isometry3.dist_eq, nrm]⟩
theorem lawOn_eq_lawOn_and (x : c.W'.M.F) : (c.fn271 x).lawOn = x.lawOn ∧ (c.fn271 x).average = x.average :=
  ⟨FinSystem.lawOn_eq_lawOn7 _ _ x, FinSystem.average_eq_average4 _ _ x⟩
theorem smulEqSmul3 (g : Ren) (x : c.W'.M.F) : c.fn271 (g • x) = g • c.fn271 x := c.g g x
theorem aux_eq_aux10 (A : ℝ≥0) (x : c.W'.M.F) : c.fn271 (x.aux11 A) = (c.fn271 x).aux11 A := FinSystem.aux_eq_aux13 _ _ A x
theorem ofRV_eq_ofRV2 {Z : Omega → Γ} (h : Loc Z) : c.fn271 (ofRV c.W' Z) = ofRV W Z := c.F _ (ker_isTame h)
theorem mem_range_iff_stepMem (y : W.M.F) : y ∈ Set.range c.fn271 ↔ StepMemExists W y := by
  refine ⟨?_, fun h => FinSystem.eq143 _ _ fun t => (c.range Unit _).2 (h t)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨x.step t, rfl⟩
theorem dependsOnRV_iff_dependsOnRV (Z : Omega → Γ) (x : c.W'.M.F) : DependsOnRV Z (c.fn271 x) ↔ DependsOnRV Z x :=
  forall₂_congr fun g _ => by rw [← c.smulEqSmul3, c.isometry3.injective.eq_iff]
private theorem dist_eq_dist9 (x y : c.W'.M.F) : dist (c.fn271 x) (c.fn271 y) = dist x y := c.isometry3.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} (c : Core W)
private theorem andDepends_iff_exists_andDepends {Γ : Type} {Z : Omega → Γ} {y : W.M.F} : AndDependsOnRVStructure W Z y ↔ ∃ x, AndDependsOnRVStructure c.W' Z x ∧ c.fn271 x = y := by
  constructor
  · rintro ⟨hX, eqGt5⟩
    obtain ⟨x, rfl⟩ := (c.mem_range_iff_stepMem y).2 hX
    exact ⟨x, ⟨fun t => (c.dense.dense Unit).ge trivial, (c.dependsOnRV_iff_dependsOnRV Z x).1 eqGt5⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(c.mem_range_iff_stepMem _).1 ⟨x, rfl⟩, (c.dependsOnRV_iff_dependsOnRV Z x).2 hx.2⟩
private def combEqComb [NeZero p] {n η Λ} (𝒥 : CombFintypeImp c.W' n η Λ) : CombFintypeImp W n η Λ where
  comb E a := c.fn271 (𝒥.comb E a)
  add_eq_add E a b h := by rw [𝒥.add_eq_add E a b h, c.eq539]
  smulEq2 E t a h := by rw [𝒥.smulEq2 E t a h, c.smul_eq_smul43]
  gram E a b h := by rw [(c.inner__eq_inner__and _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  field157 E a g h := by rw [← c.smulEqSmul3, 𝒥.field157 E a g h]
  fintypeDecidableEqImpOmegaImp E E' a h h' hd := by rw [𝒥.fintypeDecidableEqImpOmegaImp E E' a h h' hd]
  eq_gt E a α γ β χ i h6 h hl := by rw [𝒥.eq_gt E a α γ β χ i h6 h hl]
  omegaImpZModPowOmega E Z κ a ϱ h eqGt5 h8 := by
    rw [← c.ofRV_eq_ofRV2 eqGt5.2.1, ← c.smul_eq_smul43, ← c.eq539, ← c.eq539, 𝒥.omegaImpZModPowOmega E Z κ a ϱ h eqGt5 h8]
  mass E a h := by rw [← c.ofRV_eq_ofRV2 h.1, (c.inner__eq_inner__and _ _).1, 𝒥.mass E a h]
  omegaImpZMod2 E Z a h eqGt5 := by rw [← c.ofRV_eq_ofRV2 (h.1.paired eqGt5.2.1), (c.inner__eq_inner__and _ _).1, 𝒥.omegaImpZMod2 E Z a h eqGt5]
  fintypeDecidableEqImpOmegaImp2 E a _ := (c.mem_range_iff_stepMem _).1 ⟨_, rfl⟩
  prod E Z a b y y' h eqGt5 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.andDepends_iff_exists_andDepends.1 hy
    obtain ⟨x', hx', rfl⟩ := c.andDepends_iff_exists_andDepends.1 hy'
    rw [← c.eq539, ← c.eq539, c.dist_eq_dist9, c.dist_eq_dist9, c.dist_eq_dist9, 𝒥.prod E Z a b x x' h eqGt5 hx hx']
  pos E Z a y h eqGt5 hy := by
    obtain ⟨x, hx, rfl⟩ := c.andDepends_iff_exists_andDepends.1 hy
    rw [(c.inner__eq_inner__and _ _).1]
    exact 𝒥.pos E Z a x h eqGt5 hx
  moment E a k h := by
    rw [(c.lawOn_eq_lawOn_and _).1, (c.inner__eq_inner__and _ 0).2]
    exact 𝒥.moment E a k h
  omegaImpZModPowGe E E' a ϱ h h' h8 := by
    rw [c.dist_eq_dist9]
    exact 𝒥.omegaImpZModPowGe E E' a ϱ h h' h8
  mean E a h := by rw [(c.lawOn_eq_lawOn_and _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem combEq_eq [NeZero p] {n η Λ} (𝒥 : CombFintypeImp c.W' n η Λ) (l j E₁ E₂ s) :
    (c.combEqComb 𝒥).fn257 l j E₁ E₂ s = c.fn271 (𝒥.fn257 l j E₁ E₂ s) := rfl
theorem finOmega_and_fintype_imp [NeZero p] {n η Λ} (𝒥 : CombFintypeImp c.W' n η Λ) (h : 𝒥.FinOmegaImp) : ∃ c3 : CombFintypeImp W n η Λ, c3.FinOmegaImp ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → Omega → ZMod (p ^ n)) a, c3.comb E a = c.fn271 (𝒥.comb E a) := by
  refine ⟨c.combEqComb 𝒥, fun l j E₁ E₂ N s hE hN => ?_, fun _ _ => rfl⟩
  have hom := frobLimit_eq_gt_eq2 p (N.map (ptEmb p))
    (fun v => (lo η l).toNNReal • 𝒥.fn257 l j E₁ E₂ (Function.invFun (ptEmb p) v)) (ptEmb p s) c.φ (c.dimOf Unit)
  change frobLimit p _ (fun v => c.fn271 _) _ = c.fn271 _ at hom
  simp only [c.combEq_eq, ← c.smul_eq_smul43, hom, c.dist_eq_dist9, (c.inner__eq_inner__and _ 0).2]
  exact h l j E₁ E₂ N s hE hN
end Core

end CoreLib.ModP

module

public import Arithmetic.CoreLib.ModularVal.ZeroLeRel
public import Arithmetic.CoreLib.TendstoAtTopAndFilter
import Arithmetic.CoreLib.NSEq.QuotientEqGtVariable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure ValLattice.Struct29 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, ValLattice (L i)] (N : Type u) [ValLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  clsEqGt2 : ∀ a, val (cls a) = fn139 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), totalOf (L i) ≤ C
theorem ValLattice.nonempty_struct2 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, ValLattice (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), totalOf (L i) ≤ C) :
    ∃ (N : Type u) (_ : ValLattice N), Nonempty (ValLattice.Struct29 𝒰 L N) :=
  letI := NSEq25.QuotientEqGtVariable.eqS h
  ⟨NSEq25.QuotientEqGtVariable 𝒰 L, this, ⟨⟨NSEq25.QuotientEqGtVariable.eqEq6 𝒰 L, NSEq25.QuotientEqGtVariable.surjective_eq, fun _ => rfl, C, h⟩⟩⟩
theorem ValLattice.nonempty_struct4 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, ValLattice (L i)] (C : ℝ)
    (h : ∀ i, totalOf (L i) ≤ C) : ∃ (N : Type u) (_ : ValLattice N), Nonempty (ValLattice.Struct29 𝒰 L N) :=
  ValLattice.nonempty_struct2 𝒰 L C (.of_forall h)
namespace ValLattice.Struct29
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {N : Type u} [ValLattice N]
  (U : ValLattice.Struct29 𝒰 L N)
theorem tendsto_eq_gt4 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.clsEqGt2 a ▸ NSEq25.tendsto_eq_gt_eq_gt hC a
theorem tendsto_eq_gt_rel_rel (a b : ∀ i, L i) :
    Tendsto (fun i => ModularVal.rel (a i) (b i)) 𝒰 (𝓝 (ModularVal.rel (U.cls a) (U.cls b))) := by
  rw [ModularVal.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_eq_gt4 a).sub (U.tendsto_eq_gt4 (a ⊓ b))
theorem tendsto_eq_gt_spread6 (a b : ∀ i, L i) :
    Tendsto (fun i => ModularVal.spread (a i) (b i)) 𝒰 (𝓝 (ModularVal.spread (U.cls a) (U.cls b))) := by
  simpa only [ModularVal.spread_eq_rel_add] using (U.tendsto_eq_gt_rel_rel a b).add (U.tendsto_eq_gt_rel_rel b a)
theorem cls_le_cls_iff {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ModularVal.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => ModularVal.rel2 h ▸ U.tendsto_eq_gt_rel_rel a b,
    fun h => ModularVal.le161 (tendsto_nhds_unique (U.tendsto_eq_gt_rel_rel a b) h).le⟩
theorem eq405 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ModularVal.eq345 (tendsto_nhds_unique (U.tendsto_eq_gt_spread6 a b) (NSEq25.Eq7.aux343 h))
theorem top_eq_top : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem eq_bot_eq_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_eq_gt_totalOf : Tendsto (fun i => totalOf (L i)) 𝒰 (𝓝 (totalOf N)) := by
  have h := U.tendsto_eq_gt4 ⊤
  rwa [U.top_eq_top] at h
theorem eq491 {L' : I → Type u} [∀ i, ValLattice (L' i)] {N' : Type u} [ValLattice N'] (U' : ValLattice.Struct29 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.cls_le_cls_iff.2 (squeeze_zero' (.of_forall fun _ => ModularVal.zero_le_rel ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.cls_le_cls_iff.1 hab).const_mul C))
    exact (sub_le_sub_left (ModularVal.le79 (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_eq_gt4 _).sub (U'.tendsto_eq_gt4 _))
    (((U.tendsto_eq_gt4 a).sub (U.tendsto_eq_gt4 (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end ValLattice.Struct29

end CoreLib

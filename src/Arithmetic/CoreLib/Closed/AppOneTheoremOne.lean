module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
import Arithmetic.CoreLib.NSGenGeneralPosition.GenGeneralPositionMem
import Arithmetic.CoreLib.Closed.AlongUnitEqGtOneEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure SysAction (T : Closed2) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  field52 : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.pullback t) = app g S ⊓ (app g B).pullback t
  oplus : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.oplus B) = (app g S).oplus (app g B)
  powerOf : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.powerOf t S) = T.powerOf t (app g S)

namespace SysAction
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.SysAction Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem app_inv_app_eq (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem app_inv_eq (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem le_iff_le3 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel2 h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel2 h))⟩
theorem aux41 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [LatticeSystem.Sub.pullback_one_matrix_eq] using a.field52 g 1 S hS S' hS'
theorem bot_bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [LatticeSystem.Sub.map_zero_matrix_eq] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem rel_pow_app_eq (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ mem54 S hS, a.o]
theorem rel_app_pow_eq (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ mem54, a.o]
theorem mem53 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.fintypeLe ι hS
  rw [mem_iff_rel_pow (a.mem g S hC), a.rel_pow_app_eq g hC]
  exact (T.fin S hS).2
theorem fn269 (g : Γ) (hS : S ∈ T.L ι) : T.toSubUnitFintype.fn269 (a.app g S) = T.toSubUnitFintype.fn269 S := by
  rw [SubUnitFintype.fn269, SubUnitFintype.fn269, a.rel_pow_app_eq g (T.fintypeLe ι hS), a.rel_app_pow_eq g (T.fintypeLe ι hS)]
theorem powerOf_pow_eq (g : Γ) (t : ℝ) : a.app g (T.powerOf t (T.o.pow ι)) = T.powerOf t (T.o.pow ι) := by rw [a.powerOf g t _ mem54, a.o]
theorem memAnd3 (g : Γ) (h : T.MemAndLe S) : T.MemAndLe (a.app g S) ∧ T.fn262 (a.app g S) = T.fn262 S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.le_iff_le3 g h.1 mem54).2 h.2.1
  · rw [← a.powerOf_pow_eq g t, ← a.aux41 g h.1 (T.fintypeMemPowerOf t _ mem54), h.2.2 t ht, a.powerOf g t S h.1]
  · rw [fn262, fn262, ← a.rel g S h.1 _ (T.fintypeMemPowerOf 1 _ mem54), a.powerOf_pow_eq]
private theorem app_le_app2 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.eq2 (a.app g S) ≤ a.app g (T.eq2 S) :=
  let ⟨p, le, _⟩ := memAnd_and_le_and2 hS ho
  le221 (a.mem g S hS) (a.memAnd3 g p).1 ((a.le_iff_le3 g hS p.1).2 le)
theorem eq2 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.eq2 S) = T.eq2 (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.le_iff_le3 g hS mem54).2 ho
  have mem := (memAnd_and_le_and2 (a.mem g S hS) ho').1.1
  have back := a.app_le_app2 g⁻¹ (a.mem g S hS) ho'
  rw [a.app_inv_app_eq g hS, ← a.le_iff_le3 g (memAnd_and_le_and2 hS ho).1.1 (a.mem _ _ mem), a.app_inv_eq g mem] at back
  exact le_antisymm back (a.app_le_app2 g hS ho)
theorem memAnd_app (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.MemAndMemLeAnd s S) :
    T.MemAndMemLeAnd (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.le_iff_le3 g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.app_inv_eq g hB, a.le_iff_le3 g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.le_iff_le3 g hB' (hs A hA)).1 ?_
  rw [a.app_inv_eq g hB]
  exact low _ ⟨A, hA, rfl⟩

def appOneTheorem (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.mem53 g A.2⟩
theorem appOne_eq_appOne (g : Γ) (A B : T.L Unit) : a.appOneTheorem g (A ⊓ B) = a.appOneTheorem g A ⊓ a.appOneTheorem g B :=
  Subtype.ext (a.aux41 g (T.fintypeLe _ A.2) (T.fintypeLe _ B.2))
theorem appOne_eq (g : Γ) (A : T.L Unit) : val (a.appOneTheorem g A) = val A := a.fn269 g A.2
theorem appOne_shift_eq_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.appOneTheorem g (ShiftLattice.shift s A) = ShiftLattice.shift s (a.appOneTheorem g A) := by
  have e : ∀ B : T.L Unit, (ShiftLattice.shift s B).1 = T.powerOf (-s) B.1 := fun B => by rw [T.fintypePowerOfOne, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.powerOf g _ _ (T.fintypeLe _ A.2)).trans (e (a.appOneTheorem g A)).symm))
theorem appOne_base_eq_base (g : Γ) : a.appOneTheorem g ShiftLattice.base = ShiftLattice.base := Subtype.ext (a.o g Unit)
theorem appOne_le_shift_appOne (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.appOneTheorem g n.pt ≤ ShiftLattice.shift s (a.appOneTheorem g n.pt) :=
  (PosPath.eqChainEq _ (a.appOne_eq_appOne g) (a.appOne_eq g) (a.appOne_shift_eq_shift g) (a.appOne_base_eq_base g) n).chain s hs
theorem integrableOn_eq_gt_rel_appOne_shift_base (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ModularVal.rel (a.appOneTheorem g n.pt) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) :=
  (PosPath.eqChainEq _ (a.appOne_eq_appOne g) (a.appOne_eq g) (a.appOne_shift_eq_shift g) (a.appOne_base_eq_base g) n).field160
theorem integrableOn_eq_gt_rel_base_shift_appOne (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ModularVal.rel ShiftLattice.base (ShiftLattice.shift r (a.appOneTheorem g n.pt))) (Set.Ioi 0) :=
  (PosPath.eqChainEq _ (a.appOne_eq_appOne g) (a.appOne_eq g) (a.appOne_shift_eq_shift g) (a.appOne_base_eq_base g) n).field158
def appOneTheoremOne (g : Γ) (n : T.X) : T.X := ⟨a.appOneTheorem g n.pt, a.appOne_le_shift_appOne g n, a.integrableOn_eq_gt_rel_appOne_shift_base g n, a.integrableOn_eq_gt_rel_base_shift_appOne g n⟩
theorem appOne_one_eq (n : T.X) : a.appOneTheoremOne 1 n = n := PosPath.ext (Subtype.ext (a.one _ (T.fintypeLe _ n.pt.2)))
theorem appOne_mul_eq_appOne (g h : Γ) (n : T.X) : a.appOneTheoremOne (g * h) n = a.appOneTheoremOne g (a.appOneTheoremOne h n) :=
  PosPath.ext (Subtype.ext (a.mul g h _ (T.fintypeLe _ n.pt.2)))
theorem isometry_appOne (g : Γ) : Isometry (a.appOneTheoremOne g) :=
  PosPath.isometry_eqChain _ (a.appOne_eq_appOne g) (a.appOne_eq g) (a.appOne_shift_eq_shift g) (a.appOne_base_eq_base g)
theorem appOne_eq2 (g : Γ) : a.appOneTheoremOne g PosPath.o = PosPath.o := PosPath.ext (a.appOne_base_eq_base g)
def smulEqOne_smulEqMul_smul : MulAction Γ T.X where
  smul := a.appOneTheoremOne
  one_smul := a.appOne_one_eq
  mul_smul := a.appOne_mul_eq_appOne
theorem mul_equiv_eq_appOne : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.appOneTheoremOne g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.appOneTheoremOne g
      invFun := a.appOneTheoremOne g⁻¹
      left_inv := fun n => by rw [← appOne_mul_eq_appOne, inv_mul_cancel, appOne_one_eq]
      right_inv := fun n => by rw [← appOne_mul_eq_appOne, mul_inv_cancel, appOne_one_eq]
      isometry_toFun := a.isometry_appOne g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.appOne_mul_eq_appOne g h), fun _ _ => rfl⟩
end SysAction

theorem app_eq7 (T : Closed2) {A : Type} (U : A → T.Sub Unit) (gen : T.toSubUnitFintype.GeneralPosition U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (fn269 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), ExistsEq v →
      T.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => U (ψ g (α i))) = T.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.powerOf t (U α) ∧ ∀ g, U (ψ g α') = T.powerOf t (U (ψ g α))) :
    ∃ a : T.SysAction Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, NSGenGeneralPosition.GenGeneralPositionMem U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (AbsGenUnit.eq_eq8 T.toSubUnitFintype T.toSubUnitFintype U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α fn94 => by rw [NNReal.coe_one, one_mul]; exact fn269 g v α fn94) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have h6 : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → NSGenGeneralPosition.Struct58 U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .aux37 gen hS
  have h8 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, NSGenGeneralPosition.Struct58 U (U ∘ ψ h) S S' →
      NSGenGeneralPosition.Struct58 U (U ∘ ψ g) S' S'' → NSGenGeneralPosition.Struct58 U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).struct_comp h₁ h₂
  have field49 : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, NSGenGeneralPosition.Struct58 U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).struct54 hS'
    have h₂ := (c g).struct54 h₁.right
    have h := h8 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).eq301 h (h6 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).fn277
    mem := fun g _ _ _ hS => ((c g).struct54 hS).right
    one := fun _ hS => (c 1).eq302 (h6 hS)
    mul := fun g h _ _ _ hS =>
      (c _).eq302 (h8 g h ((c h).struct54 hS) ((c g).struct54 ((c h).struct54 hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).rel_eq_rel12 ((c g).struct54 hS) ((c g).struct54 hS')
    o := fun g _ _ => (c g).eq302 (c g).struct_pow
    sup := fun g _ _ _ hS _ hS' => (c g).eq302 (((c g).struct54 hS).aux20 ((c g).struct54 hS'))
    map := fun g _ _ _ _ t _ hS => (c g).eq302 ((c g).struct_map t ((c g).struct54 hS))
    field52 := fun g _ _ _ _ t _ hS _ hB =>
      (c g).eq302 ((c g).struct_pullback2 (field49 g) t ((c g).struct54 hS) ((c g).struct54 hB))
    oplus := fun g _ _ _ _ _ hS _ hB => (c g).eq302 (((c g).struct54 hS).oplus ((c g).struct54 hB))
    powerOf := fun g t _ _ _ hS => (c g).eq302 ((c g).struct_powerOf t ((c g).struct54 hS)) },
    fun g α => (c g).eq302 ((c g).struct55 α)⟩
end Closed2

end CoreLib

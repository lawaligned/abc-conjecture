module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap
import Arithmetic.CoreLib.NSMemOneIff.InfEqGtPairedInl
import Arithmetic.CoreLib.NSMemOneIff.InjectiveEqOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def ExistsMemUnit (M : LatticeSystem.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem existsMem_iff_exists_memOne {f : M.W →ₗ[R] M.W} : M.ExistsMemUnit f ↔ ∃ Γ, NSMemOneIff.MemOneIff Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem ExistsMemUnit.mul {f g : Module.End R M.W} (hf : M.ExistsMemUnit f) (hg : M.ExistsMemUnit g) : M.ExistsMemUnit (f * g) := by
  obtain ⟨Γ, hΓ⟩ := existsMem_iff_exists_memOne.1 hf
  obtain ⟨Δ, hΔ⟩ := existsMem_iff_exists_memOne.1 hg
  exact existsMem_iff_exists_memOne.2 ⟨_, hΓ.mul hΔ⟩
theorem ExistsMemUnit.add {f g : Module.End R M.W} (hf : M.ExistsMemUnit f) (hg : M.ExistsMemUnit g) : M.ExistsMemUnit (f + g) := by
  obtain ⟨Γ, hΓ⟩ := existsMem_iff_exists_memOne.1 hf
  obtain ⟨Δ, hΔ⟩ := existsMem_iff_exists_memOne.1 hg
  exact existsMem_iff_exists_memOne.2 ⟨_, hΓ.add hΔ⟩
theorem existsMem_algebraMap_end (r : R) : M.ExistsMemUnit (algebraMap R (Module.End R M.W) r) :=
  existsMem_iff_exists_memOne.2 ⟨_, NSMemOneIff.memOne_pullbackSel_algebraMap_end r⟩
def carrierEqAbsExistsMemMul_mem' (M : LatticeSystem.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.ExistsMemUnit f}
  mul_mem' := ExistsMemUnit.mul
  add_mem' := ExistsMemUnit.add
  algebraMap_mem' := existsMem_algebraMap_end
theorem one_map_compLeft_one (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := existsMem_iff_exists_memOne.1 f.2
  exact NSMemOneIff.pullbackSel_one_eq_one_map hΓ.mem_infEq_one_iff A ▸ Subtype.prop _
def Sub.mapEnd (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), one_map_compLeft_one f A⟩
theorem one_comap_compLeft_one (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := existsMem_iff_exists_memOne.1 f.2
  exact NSMemOneIff.pullbackSel_one_eq_one hΓ.mem_infEq_one_iff A ▸ Subtype.prop _
def Sub.oneComapCompLeft (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), one_comap_compLeft_one f A⟩
theorem Sub.mem_mapEnd_one_iff {f : M.carrierEqAbsExistsMemMul_mem'} {A : M.Sub ι} {y} :
    y ∈ (A.mapEnd f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_oneComap_one_iff {f : M.carrierEqAbsExistsMemMul_mem'} {A : M.Sub ι} {x} :
    x ∈ (A.oneComapCompLeft f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.galoisConnection_mapEnd_eq_oneComap (f : M.carrierEqAbsExistsMemMul_mem') : GaloisConnection (Sub.mapEnd (ι := ι) f) (Sub.oneComapCompLeft f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mapEnd_mul_eq_mapEnd (f g : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd (f * g) = (A.mapEnd g).mapEnd f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.mapEnd_one_eq (A : M.Sub ι) : A.mapEnd 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.mapEnd_zero_eq_bot (A : M.Sub ι) : A.mapEnd 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.mapEnd_add_le_mapEnd (f g : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd (f + g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.map_mapEnd_eq_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).mapEnd f = (A.mapEnd f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← NSMemOneIff.actOn_comp_compLeft_eq_compLeft_comp_actOn, Submodule.map_comp]
theorem Sub.pow_mapEnd_eq_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') (U : M.Sub Unit) : (U.pow ι).mapEnd f = (U.mapEnd f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.mem_one_iff_eq_gt_mem.2 fun i => ⟨_, Sub.mem_one_iff_eq_gt_mem.1 hx i, rfl⟩
  · choose x hx e using Sub.mem_one_iff_eq_gt_mem.1 hy
    exact ⟨fun i => x i (), Sub.mem_one_iff_eq_gt_mem.2 hx, funext fun i => congrFun (e i) ()⟩
def eqGtSumOneComp (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem eqGt_eq_sum_one (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') (x : ι → M.W) (k : κ) : eqGtSumOneComp t x k = ∑ i, (t k i).1 (x i) := by
  simp [eqGtSumOneComp]
theorem mem_iff_eq_gt (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = eqGtSumOneComp t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => existsMem_iff_exists_memOne.1 (t k i).2
  refine ⟨_, (NSMemOneIff.infEqGt Γ).2, fun x => (NSMemOneIff.mem_infEq_one_iff_inr_eq_sum hΓ x).trans ?_⟩
  simp only [funext_iff, eqGt_eq_sum_one]
theorem one_map_eqGt_mem (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.1.map (eqGtSumOneComp t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := mem_iff_eq_gt t
  exact NSMemOneIff.pullbackSel_one_eq_one_map (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem one_comap_eqGt_mem (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') (B : M.Sub κ) : B.1.comap (eqGtSumOneComp t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := mem_iff_eq_gt t
  exact NSMemOneIff.pullbackSel_one_eq_one (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.oneMapEqGt (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (eqGtSumOneComp t), one_map_eqGt_mem t A⟩
def Sub.oneComapEqGtDefCarrierEq (t : Matrix κ ι M.carrierEqAbsExistsMemMul_mem') (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (eqGtSumOneComp t), one_comap_eqGt_mem t B⟩
def fn106 (f : M.carrierEqAbsExistsMemMul_mem') : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_one_iff_inr_eq_one {f : M.carrierEqAbsExistsMemMul_mem'} {x} : x ∈ (fn106 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem mul_eq_and_mapEnd {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.carrierEqAbsExistsMemMul_mem', e * e = e ∧ Sub.mapEnd e ⊤ = A ∧ Sub.mapEnd (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := NSMemOneIff.memOne_and_eq_iff h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, existsMem_iff_exists_memOne.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem one_eq_one8 {e : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem eq148 {e e' : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (h6 : e' * e' = e')
    (h₁ : Sub.mapEnd e (⊤ : M.Sub Unit) = Sub.mapEnd e' ⊤)
    (h₂ : Sub.mapEnd (1 - e) (⊤ : M.Sub Unit) = Sub.mapEnd (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.mem_mapEnd_one_iff.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.mem_mapEnd_one_iff.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, one_eq_one8 h6]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, one_eq_one8 h6, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem mapEnd_le_iff_eq {e : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (S : M.Sub ι) :
    S.mapEnd e ≤ S ↔ S = S ⊓ Sub.mapEnd e ⊤ ⊔ S ⊓ Sub.mapEnd (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [one_eq_one8 he]) hy
private theorem Sub.mapEnd_one_eq_oneComap (f : M.carrierEqAbsExistsMemMul_mem'ˣ) (A : M.Sub ι) : A.mapEnd f.1 = A.oneComapCompLeft f⁻¹.1 := by
  refine le_antisymm ((Sub.galoisConnection_mapEnd_eq_oneComap _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mapEnd_mul_eq_mapEnd, Units.inv_mul, Sub.mapEnd_one_eq]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.pullback_oneComap_eq_oneComap (f : M.carrierEqAbsExistsMemMul_mem') (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.pullback t).oneComapCompLeft f = (B.oneComapCompLeft f).pullback t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, NSMemOneIff.actOn_comp_compLeft_eq_compLeft_comp_actOn, Submodule.comap_comp]
theorem app_eq_mapEnd_one (f : M.carrierEqAbsExistsMemMul_mem'ˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.mapEnd f.1, fun _ _ => (Sub.galoisConnection_mapEnd_eq_oneComap _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.galoisConnection_mapEnd_eq_oneComap _).l_bot⟩, fun t A => Sub.map_mapEnd_eq_mapEnd _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.mapEnd_one_eq_oneComap]
    exact (Sub.galoisConnection_mapEnd_eq_oneComap _).u_inf
  · exact (Sub.mapEnd_one_eq_oneComap f ⊤).trans (Sub.galoisConnection_mapEnd_eq_oneComap _).u_top
  · change (B.pullback t).mapEnd f.1 = (B.mapEnd f.1).pullback t
    simp only [Sub.mapEnd_one_eq_oneComap, Sub.pullback_oneComap_eq_oneComap]
private theorem memOne_one (f : M.carrierEqAbsExistsMemMul_mem') : NSMemOneIff.MemOneIff (fn106 f) f.1 := fun _ => mem_one_iff_inr_eq_one
private theorem mapEnd_eq_pullbackSel_infEq (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd f = NSMemOneIff.pullbackSelMatInl (NSMemOneIff.infEqGtPairedInl ι (fn106 f)) A :=
  Subtype.ext (NSMemOneIff.pullbackSel_one_eq_one_map (memOne_one f).mem_infEq_one_iff A).symm
private theorem oneComap_eq_pullbackSel_infEq (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) :
    A.oneComapCompLeft f = NSMemOneIff.pullbackSelMatInr (NSMemOneIff.infEqGtPairedInl ι (fn106 f)) A :=
  Subtype.ext (NSMemOneIff.pullbackSel_one_eq_one (memOne_one f).mem_infEq_one_iff A).symm
theorem Hom.carrierEq_app_eq_and {N : LatticeSystem.{u} R} (φ : M.Hom N) : ∃ ψ : M.carrierEqAbsExistsMemMul_mem' →ₐ[R] N.carrierEqAbsExistsMemMul_mem',
    (∀ f, φ.app _ (fn106 f) = fn106 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.mapEnd f) = (φ.app ι A).mapEnd (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.oneComapCompLeft f) = (φ.app ι A).oneComapCompLeft (ψ f) := by
  choose g hg using fun f : M.carrierEqAbsExistsMemMul_mem' => (memOne_one f).fn277 φ
  let ψ : M.carrierEqAbsExistsMemMul_mem' → N.carrierEqAbsExistsMemMul_mem' := fun f => ⟨g f, existsMem_iff_exists_memOne.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.carrierEqAbsExistsMemMul_mem'} {f' : N.carrierEqAbsExistsMemMul_mem'} {Γ}, NSMemOneIff.MemOneIff Γ f.1 → NSMemOneIff.MemOneIff (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).eq215 ((memOne_one _).eq216 hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (NSMemOneIff.memOne_pullbackSel_algebraMap_end r) (NSMemOneIff.app_pullbackSel_eq_pullbackSel2 φ r ▸ NSMemOneIff.memOne_pullbackSel_algebraMap_end r)
  have h6 : ∀ f, φ.app _ (fn106 f) = fn106 (ψ f) := fun f => (hg f).eq216 (memOne_one (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((memOne_one f).mul (memOne_one f'))
              (NSMemOneIff.app_pairedZero_eq_pairedZero φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((memOne_one f).add (memOne_one f'))
              (NSMemOneIff.app_pairedZero_eq_pairedZero_app φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, h6, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [mapEnd_eq_pullbackSel_infEq, mapEnd_eq_pullbackSel_infEq, NSMemOneIff.app_pullbackSel_eq_pullbackSel_app, NSMemOneIff.app_infEq_eq_infEq, h6]
    rfl
  · rw [oneComap_eq_pullbackSel_infEq, oneComap_eq_pullbackSel_infEq, NSMemOneIff.app_pullbackSel_eq_pullbackSel, NSMemOneIff.app_infEq_eq_infEq, h6]
    rfl
end LatticeSystem

end CoreLib

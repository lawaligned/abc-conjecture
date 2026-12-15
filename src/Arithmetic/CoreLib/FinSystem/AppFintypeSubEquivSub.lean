module

public import Arithmetic.CoreLib.FinSystem.AppEqOneMapSupEq
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : FinSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toLatticeSystem.ExistsMemUnit (DistribSMul.toLinearMap R M.W s))
private def toLinearMapOmitAlgebra (s : S) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem eqGt_map_toLinear_eq {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    LatticeSystem.eqGtSumOneComp (t.map (toLinearMapOmitAlgebra M h)) x = actOn M.W t x := funext fun k => LatticeSystem.eqGt_eq_sum_one _ x k
private theorem map_actOn_restrictScalars_eq {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (actOn M.W t)).restrictScalars R = (A.restrictScalars R).map (LatticeSystem.eqGtSumOneComp (t.map (toLinearMapOmitAlgebra M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, eqGt_map_toLinear_eq]
omit [SMulCommClass S R M.W] in
private theorem restrictScalars_eq_restrictScalars {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem comap_actOn_restrictScalars_eq {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (actOn M.W t)).restrictScalars R = (B.restrictScalars R).comap (LatticeSystem.eqGtSumOneComp (t.map (toLinearMapOmitAlgebra M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, eqGt_map_toLinear_eq]
include h in
theorem botMem_eq_gt_abs_restrictScalars_mem : Bot_memFintypeBot S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, map_actOn_restrictScalars_eq M h]
    exact LatticeSystem.one_map_eqGt_mem _ ⟨_, hA⟩
  fintypeMatrixMemImpComap t B hB := by
    rw [Set.mem_ofPred_eq, comap_actOn_restrictScalars_eq M h]
    exact LatticeSystem.one_comap_eqGt_mem _ ⟨_, hB⟩
def ofDataEqGt : LatticeSystem.{u} S := LatticeSystem.ofData M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (botMem_eq_gt_abs_restrictScalars_mem M h)
def restrictScalarsSubmoduleImp {ι : Type} (A : (ofDataEqGt M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem fintypeSub_ofData_eq_gt_rel_restrictScalars : FintypeSubLe (ofDataEqGt M h) fun A B => M.rel (restrictScalarsSubmoduleImp M h A) (restrictScalarsSubmoduleImp M h B) where
  rel2 hAB := M.rel2 hAB
  fintypeSubRelEqRel A B := M.fintypeSubRelEqRel (restrictScalarsSubmoduleImp M h A) (restrictScalarsSubmoduleImp M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : restrictScalarsSubmoduleImp M h (A.map t ⊔ B) = (restrictScalarsSubmoduleImp M h A).oneMapEqGt (t.map (toLinearMapOmitAlgebra M h)) ⊔ restrictScalarsSubmoduleImp M h B :=
      Subtype.ext ((restrictScalars_eq_restrictScalars (S := S) M _ _).trans (congrArg (· ⊔ (restrictScalarsSubmoduleImp M h B).1) (map_actOn_restrictScalars_eq M h t A.1)))
    have e' : restrictScalarsSubmoduleImp M h (B.pullback t) = (restrictScalarsSubmoduleImp M h B).oneComapEqGtDefCarrierEq (t.map (toLinearMapOmitAlgebra M h)) :=
      Subtype.ext (comap_actOn_restrictScalars_eq M h t B.1)
    rw [e, e', M.toLatticeSystemRelFintypeSubImp.rel_oneMap_eq_rel_oneComap]
private def oneToAddSubmonoidEq {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (ofDataEqGt M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem mapEnd_le2 {ι : Type} [Fintype ι] (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).mapEnd f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.mapEnd f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.rel_le_rel_add_rel _ (A n) B).trans ?_))
  rw [add_comm, ← M.toLatticeSystemRelFintypeSubImp.rel_eq_rel8 (B.mapEnd f), M.toLatticeSystemRelFintypeSubImp.rel_mapEnd_eq_rel_oneComap]
  exact add_le_add le_rfl (M.toLatticeSystemRelFintypeSubImp.rel_le_rel3 B ((LatticeSystem.Sub.galoisConnection_mapEnd_eq_oneComap f).le_u (hA n)))
theorem strictFintype_ofData_eq_gt :
    StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData (ofDataEqGt M h) (fun A B => M.rel (restrictScalarsSubmoduleImp M h A) (restrictScalarsSubmoduleImp M h B)) (fintypeSub_ofData_eq_gt_rel_restrictScalars M h)) where
  strict e := M.strict e
  complete := LatticeSystemRelFintypeSubImp.completeVarieties2 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.aux363 (fun n => restrictScalarsSubmoduleImp M h (A n)) hA
    refine ⟨oneToAddSubmonoidEq M h B fun s x hx => mapEnd_le2 M (toLinearMapOmitAlgebra M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def ofDataEqGtRelRestrictScalars : FinSystem.{u} S := FinSystem.ofData (LatticeSystemRelFintypeSubImp.ofData (ofDataEqGt M h) (fun A B => M.rel (restrictScalarsSubmoduleImp M h A) (restrictScalarsSubmoduleImp M h B))
  (fintypeSub_ofData_eq_gt_rel_restrictScalars M h)) (strictFintype_ofData_eq_gt M h)
end Over

structure AppFintypeSubEquivSub (M : FinSystem.{u} R) (N : FinSystem.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  fintypeEq : ∀ ι [Fintype ι] A, dimOf (app ι A) = dimOf A
  fintypeMatrix2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  fintypeMatrix3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.pullback t) = (app κ B).pullback (t.map (algebraMap R S))
section Fractions
variable (M : FinSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem eq_smul_iff_smul {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem existsMem_toLinearMap : M.toLatticeSystem.ExistsMemUnit (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (LatticeSystem.Sub.pullback (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero, DistribSMul.toLinearMap_apply, eq_smul_iff_smul hq e]
  simp [funext_iff, actOn_eq_sum_smul, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem smul_mem_one {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : LatticeSystem.Sub.pullback (M := M.toLatticeSystem) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 (LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.1 hy)
    rw [smul_eq_smul40, actOn_one_matrix_eq2, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 this
  have field49 : A.map (q • (1 : Matrix ι ι R)) = A :=
    eq282 ((LatticeSystem.Sub.map_smul_le_map q 1 A).trans (LatticeSystem.Sub.map_one_matrix_eq A).le) (dimOf_eq_map_eq_dimOf ker A).ge
  obtain ⟨a, ha, fieldMulEqProdFinPow⟩ := LatticeSystem.Sub.mem_map_one_iff_exists_mem_one.1 (field49.ge (A.1.smul_mem r hx))
  rw [smul_eq_smul40, actOn_one_matrix_eq2, ← eq_smul_iff_smul hq e] at fieldMulEqProdFinPow
  exact fieldMulEqProdFinPow ▸ ha
end Fractions
private theorem nonempty_appFintype5 (M : FinSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FinSystem.{u} S, Nonempty (AppFintypeSubEquivSub M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toLatticeSystem.ExistsMemUnit (DistribSMul.toLinearMap R M.W s) := fun s => existsMem_toLinearMap M (hq s) (e s)
  have h6 : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      actOn M.W (t.map (algebraMap R S)) x = actOn M.W t x := fun t x => funext fun k => by simp [actOn_eq_sum_smul]
  refine ⟨ofDataEqGtRelRestrictScalars M h, ⟨⟨fun ι _ =>
    { toFun A := oneToAddSubmonoidEq M h A fun s _ => smul_mem_one M (hq s) (e s) A
      invFun := restrictScalarsSubmoduleImp M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => LatticeSystem.Sub.ext fun y => ?_, fun t A => LatticeSystem.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← h6 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (h6 t x).symm)
private theorem nonempty_appFintype3 (M : FinSystem.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, LatticeSystem.Sub.pullback (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FinSystem.{u} S, Nonempty (AppFintypeSubEquivSub M N) := by
  have h6 : ∀ (q : R) (x : Unit → M.W), actOn M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [actOn_eq_sum_smul]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 ((h q q.2).le (LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.2 (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [h6]
      exact funext fun _ => hw
    · have field49 := eq282 le_top (dimOf_eq_map_eq_dimOf (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := LatticeSystem.Sub.mem_map_one_iff_exists_mem_one.1 (field49.ge (LatticeSystem.Sub.mem_top_sub_one fun _ => w))
      rw [h6] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine nonempty_appFintype5 M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem nonempty_appFintype2 (M : FinSystem.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : LatticeSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FinSystem.{u} S, Nonempty (AppFintypeSubEquivSub M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [actOn_eq_sum_smul] using congrFun (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine nonempty_appFintype5 M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
theorem nonempty_appFintype4 (M : FinSystem.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → LatticeSystem.Sub.pullback (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FinSystem.{u} ℚ, Nonempty (AppFintypeSubEquivSub M N) :=
  nonempty_appFintype3 M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
theorem nonempty_appFintype (M : FinSystem.{u} ℤ) (n : ℕ)
    (h : LatticeSystem.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FinSystem.{u} (ZMod n), Nonempty (AppFintypeSubEquivSub M N) :=
  nonempty_appFintype2 M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end FinSystem

end CoreLib

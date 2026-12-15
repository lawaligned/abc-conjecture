module

public import Arithmetic.CoreLib.Basic
public import Arithmetic.CoreLib.LatticeSystem.SymmPiProdEq
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSPred6
open ProjLine LatticeSystem FinSystem
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem mul_eq_one_and {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (actOn W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨actOn W s x, trivial, funext fun i => ?_⟩
    rw [actOn_eq_actOn_mul, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [actOn_eq_sum_smul, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show actOn W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [actOn_eq_sum_smul, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem mem_one_iff_eq_gt_mem_one2 {M : LatticeSystem.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.fn169 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.mem_piProd_one_iff_eq_gt (Sub.mem_pullback_one_iff_actOn_mem_one.trans ?_)
  rw [actOn_eq_gt Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.mem_piProd_one_iff_eq_gt

variable {M : FinSystem.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def oneEqOne (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem eq_gt_actOn_oneEq (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => actOn M.W (oneEqOne ι t) z ((i, q.1), q.2)) = actOn M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [actOn_eq_sum_smul, oneEqOne, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem eq_gt_mem_one3 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem flat_symmPi_eq_piProd (h : s * t = 1) (A : M.Sub ι) {T : (M.toLatticeSystem.power2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((symmPiProdEq κ A).fn169 T) = (Sub.piProd fun _ : ρ => A).map (oneEqOne ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, actOn M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, mem_symm_power2_sub, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => mem_flat_one_iff_elim.trans (mem_one_iff_eq_gt_mem_one2.trans ⟨fun ⟨col, eqGt15⟩ => ?_, ?_⟩)
  · refine ⟨fun q => actOn M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.mem_piProd_one_iff_eq_gt.2 fun j => ?_, funext fun q => ?_⟩
    · exact eq_gt_mem_one3 (s j) fun m => mem_symmPi_one_iff.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (eqGt15 q.1.1)
      refine (congrFun (eq_gt_actOn_oneEq t _ q.1.1) (q.1.2, q.2)).trans ?_
      change actOn M.W t (actOn M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, actOn_eq_actOn_mul s, h, actOn_one_matrix_eq2, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => mem_symmPi_one_iff.2 fun k => ?_, fun i => (row _).2 ⟨_, (eq_gt_actOn_oneEq t z i).symm⟩⟩
    rw [show (fun i => actOn M.W (oneEqOne ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (eq_gt_actOn_oneEq t z i) (m, k)]
    exact eq_gt_mem_one3 _ (Sub.mem_piProd_one_iff_eq_gt.1 hz)

theorem dimOf_eq_piProd_eq_gt_eq_card (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    dimOf (M := M) (Sub.piProd fun _ : ρ => A) = Fintype.card ρ * dimOf A := by
  simp [dimOf_piProd_sub_eq]

theorem dimOf_map_eq_dimOf (t : Matrix μ ι K) (h : ∀ x, actOn M.W t x = 0 → x = 0) (A : M.Sub ι) :
    dimOf (M := M) (A.map t) = dimOf A := by
  have ker : A ⊓ Sub.pullback t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [dimOf_eq_dimOf_map t A, ker, dimOf_bot_sub_eq, add_zero]

theorem dimOf_eq_flat_symmPi (h : s * t = 1) (A : M.Sub ι) {T : (M.toLatticeSystem.power2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    dimOf (M := M) (flat ((symmPiProdEq κ A).fn169 T)) = Fintype.card ρ * dimOf A := by
  rw [flat_symmPi_eq_piProd h A hT, dimOf_map_eq_dimOf, dimOf_eq_piProd_eq_gt_eq_card]
  refine fun z hz => funext fun q => ?_
  have e : actOn M.W t (fun j => z (q.1, j)) = 0 := by rw [← eq_gt_actOn_oneEq, hz]; rfl
  have := congrArg (actOn M.W s) e
  rw [actOn_eq_actOn_mul, h, actOn_one_matrix_eq2, map_zero] at this
  exact congrFun this q.2

theorem dimOf_eq_map_top (h : s * t = 1) : dimOf (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.totalOf := by
  rw [dimOf_map_eq_dimOf, dimOf_top_sub_eq]
  intro x hx
  rw [← actOn_one_matrix_eq2 (R := K) x, ← h, actOn_mul_eq_actOn2, hx, map_zero]

def aux38 (M : FinSystem.{0} K) : FinSystem.{0} K := (M.power2 (Fin 2)).fn250 (1 / 2) (by norm_num)

theorem dimOf_eq_aux_eq (A : (M.toLatticeSystem.power2 (Fin 2)).Sub ι) : dimOf (M := aux38 M) A = dimOf (M := M) (flat A) / 2 := by
  refine (dimOf_eq_mul_dimOf (M.power2 (Fin 2)) _ _ A).trans ?_
  rw [dimOf_eq_power2_eq]
  push_cast
  ring

def fn234 (M : FinSystem.{0} K) : M.toLatticeSystem.Hom (aux38 M).toLatticeSystem := appEqMap_sup' M.toLatticeSystem (Fin 2)

theorem dimOf_eq_aux_app (A : M.Sub ι) : dimOf (M := aux38 M) ((fn234 M).app ι A) = dimOf A := by
  refine (dimOf_eq_aux_eq (symmPiProdEq (Fin 2) A)).trans ?_
  rw [flat_symmPi_eq_piProd_eq_gt, dimOf_eq_piProd_eq_gt_eq_card]
  simp

theorem indep_range_app_unit (hM : M.totalOf = 1) {𝒰 : Set ((aux38 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.Pred (f.compLeft (Fin 2))) :
    Indep (Set.range ((fn234 M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := struct_and_app_eq (𝒱 := Set.univ) (fn234 M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := mul_eq_one_and (flat (M := M.toLatticeSystem) (κ := Fin 2) T).1
    fun f x hx => hT.predPred (h f) _ hx
  have e' : flat (M := M.toLatticeSystem) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [dimOf_eq_aux_app, dimOf_eq_aux_eq T, e', dimOf_eq_map_top hst, hM]
  refine (dimOf_eq_aux_eq ((symmPiProdEq (Fin 2) A).fn169 T)).trans ?_
  rw [dimOf_eq_flat_symmPi hst A e']
  ring
end CoreLib.ModP.NSPred6

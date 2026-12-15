module
public import Arithmetic.CoreLib.JetTheory.BigSumRangeEq
public import Arithmetic.CoreLib.JetTheory.DistEqGtPowLe
public import Arithmetic.CoreLib.ModP.ISupAlongEqGtStep
import Arithmetic.CoreLib.JetTheory.MemLam
import Arithmetic.CoreLib.JetTheory.DisjointOne
import Arithmetic.CoreLib.ModP.ZeroEqEqGtSpan

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : IsValid p γ lam)
namespace ImpImp4
include ok

theorem zeroMem_abs_cone_existsFin (g : fn85 p m) : ZeroMemSmulGeZero {y | Cone (S.existsFinExistsLe γ lam ι '' {N | Struct42 g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, fn218, hx, hy, hz⟩ := ((struct52 g).and ((S.mem_lam ok hx).and
    ((S.mem_lam ok hy).and (S.mem_lam ok hz)))).exists
  exact (S.zeroMem_lam ok fn218).add x hx y hy z hz

theorem pred78 (g : fn85 p m) (y : W.M.F) (h : Cone (S.existsFinExistsLe γ lam ι '' {N | Struct42 g N}) y) : Pred14 y :=
  let ⟨_, fn218, hy⟩ := ((struct52 g).and (S.mem_lam ok h)).exists
  S.pred61 ok fn218 hy

theorem aux503 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, RFiltration.Opposite (S.existsFinExistsLe γ lam ι (addMul (ModP.absEqGt (1 : fn85 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = addMul (ModP.absEqGt (1 : fn85 p m) l) j') ∨ AndLeOr 1 l N →
      RFiltration.Pred64 (S.existsFinExistsLe γ lam ι (addMul (ModP.absEqGt (1 : fn85 p m) l) j)) o (S.existsFinExistsLe γ lam ι N) := by
  have line : ∀ j' ≤ j, S.existsFinExistsLe γ lam ι (addMul (ModP.absEqGt (1 : fn85 p m) l) j') = S.G γ (m + 1) j' (linFormDefOneDef ι (basisVec l : VecPow p m)) :=
    fun j' h => (S.existsFin_lam_eq_existsFin2 (addMul4 _ _)).trans (S.existsFin_addMul_eq_add ok.pf existsAbs_basisVec_vecPow (h.trans hj))
  obtain ⟨o, opposite2, hN, on, pred5⟩ := S.opposite_add_one_linForm (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, opposite2, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ pred5 j' h
  · obtain ⟨d, hd⟩ := S.supportedIn_existsFin_lam (ι := ι) ok off
    have eqvIsEqvIsEqvIs := S.eqvIs3 ok.pf hj
    have x2 := (eqvIsEqvIsEqvIs.eqv.dependsOnRV (isUniform_linForm_basisVec_vecPow (ι := ι) (l := l))).supportedIn5 (dependsOn_linForm_basisVec_vecPow (Finset.mem_singleton_self _))
    rw [opposite2.eq_pred_iff, inner__eq_inner_, inner__eq_zero22 disjoint_one (eqvIsEqvIsEqvIs.inPolar _ isUniform_linForm_basisVec_vecPow) x2 hd, inner__eq_inner_,
      inner__eq_zero22 disjoint_one hN on hd, add_zero]

open Classical in
private theorem existsFin_lam_eq_existsFin {N : Struct50 p m} (h : OrAtTopDef N) : ∀ᶠ d in atTop, S.existsFinExistsLe γ lam ι N =
    if N.FG then S.existsFinImpLeAdd γ ι (N ⊓ low p m d) else S.existsFinImpLeAdd γ ι (N ⊓ low p m d) ⊞₂ S.bigSumRangeEq γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := iff_exists_le_low.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.existsFin_lam_eq_existsFin2 fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d field35
    rw [ite_eq_right cof.not2, S.existsFin_lam_eq_existsFin_low_bigSum_lam ok field35]

theorem fintypeMatrix_eq_gt_eq : NSDependsOnRV.FintypeMatrixImpDimOfEq (fun N : {N : Struct50 p m // OrAtTopDef N} => S.existsFinExistsLe γ lam ι N.1)
    fun (g : fn85 p m) N => ⟨eqEq9 g N.1, N.2.eqEq9 g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, eq9⟩ := ((eqEq_low_eq_low g).and (eventually_all.2 fun i =>
    (S.existsFin_lam_eq_existsFin (ι := ι) ok (a i).2).and (S.existsFin_lam_eq_existsFin (ι := ι) ok ((a i).2.eqEq9 g)))).exists
  have move : ∀ N : Struct50 p m, fn258 _ ι g • S.existsFinImpLeAdd γ ι (N ⊓ low p m d) = S.existsFinImpLeAdd γ ι (eqEq9 g N ⊓ low p m d) := fun N => by
    rw [S.smul_existsFin_eq_existsFin ok.pf (aux372 (low2 d) inf_le_right), eqEq_eq_eqEq3, fix]
  have top : fn258 _ ι g • S.existsFinImpLeAdd γ ι (low p m d) = S.existsFinImpLeAdd γ ι (low p m d) := by rw [S.smul_existsFin_eq_existsFin ok.pf (low2 d), fix]
  have pred5 := fun N : Struct50 p m => S.pred_existsFin_low_bigSum_lam_existsFin (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (eq9 i).1, fun i => (eq9 i).2, eqEq_iff]
  exact NSDependsOnRV.dimOf_iSup_eq_gt_eq_dimOf_iSup (W.act.hom (fn258 _ ι g)) (W.fintypeSubDimOf _) (S.opposite_existsFin_low_bigSum ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨pred5 _, pred5 _⟩) (fun i => ⟨pred5 _, pred5 _⟩) _ t α

end ImpImp4
end CoreLib.JetTheory

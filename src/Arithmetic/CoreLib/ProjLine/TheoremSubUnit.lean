module

public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
import Arithmetic.CoreLib.NSActOnOne.OfDataEqPushforwardEqUnit
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
import Arithmetic.CoreLib.NSDistLeDist.DistPowLeDist

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M N : FinSystem.{0} K}

structure AppFintypeSub (M N : FinSystem.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  appEqApp2 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  fintypeMatrix2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  subLe : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → FinSystem.dimOf (app ι A) - FinSystem.dimOf (app ι B) ≤ FinSystem.dimOf A - FinSystem.dimOf B
  appBotEqBot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem AppFintypeSub.app_pullback_le_app (π : AppFintypeSub M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.pullback t) ≤ (π.app κ B).pullback t :=
  LatticeSystem.Sub.map_le_iff_le_pullback.1 ((π.fintypeMatrix2 t _).ge.trans ((π.app κ).mono (LatticeSystem.Sub.pullback_map_le t B)))
private theorem AppFintypeSub.app_iSup_eq_iSup_app (π : AppFintypeSub M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.appEqApp2 (π.appBotEqBot ι)
private theorem AppFintypeSub.app_boxProd_le_boxProd (π : AppFintypeSub M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (boxProd A) ≤ boxProd A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.app_pullback_le_app _ _).trans (LatticeSystem.Sub.aux293 _ (h j)))
private theorem AppFintypeSub.app_add_le_add (π : AppFintypeSub M N) {k : ℕ} {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.add3 e e') ≤ D'.add3 e e' := by
  have fn231 : ∀ e, π.app _ (D.fn138 e) ≤ D'.fn138 e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.fintypeMatrix2 _ _).trans_le ?_)
    rw [hg, hR]
    exact LatticeSystem.Sub.map_le_map2 _ (π.app_boxProd_le_boxProd fun j => hz v _)
  have h6 : ∀ e e', π.app _ (D.addOne e e') ≤ D'.addOne e e' := fun e e' =>
    (π.app_iSup_eq_iSup_app _).trans_le (iSup_mono fun i => (π.fintypeMatrix2 _ _).trans_le (LatticeSystem.Sub.map_le_map2 _ (fn231 e)))
  have h8 : D'.eq_add = D.eq_add := by rw [Data2.eq_add, Data2.eq_add, hR]
  have hl : D'.mul11 = D.mul11 := by rw [Data2.mul11, Data2.mul11, hg, hR]
  rw [Data2.add3, Data2.add3, h8, hl]
  exact (π.app_pullback_le_app _ _).trans (LatticeSystem.Sub.aux293 _ (h6 _ _))
private theorem and2 [Infinite K] {k : ℕ} (D : Data2 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data2 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.eqGtTheoremPred.eq20 p = D.eqGtTheoremPred.eq20 p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using smul_eq_aux_sum D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem AppFintypeSub.app_unit_step_le_step [Infinite K] (π : AppFintypeSub M N) {k : ℕ} (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.eqGtTheoremPred.eq20 p).step a) ≤ (D'.eqGtTheoremPred.eq20 p).step a := by
  obtain ⟨E, h6, h8, h9, h10⟩ := and2 D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', h11, h14, h15, h16⟩ := and2 D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := h15.trans h9.symm
  have idx : E'.fn248 a = E.fn248 a := by rw [Data2.fn248, Data2.fn248, Data2.eq_add, Data2.eq_add, hR]
  rw [← h10, ← h16, Data2.step_eq_theoremPred, Data2.step_eq_theoremPred, idx, Data2.theoremPred_eq_add_map _ _ hp, Data2.theoremPred_eq_add_map _ _ hp, π.fintypeMatrix2]
  exact LatticeSystem.Sub.map_le_map2 _ (π.app_add_le_add (by rw [h6, h11, hg]) hR (by rwa [h8, h14]) _ _)

abbrev fn148 (A B : M.Sub Unit) (h : B ≤ A) : FinSystem.{0} K := M.toLatticeSystemStrictFintypeSubRel.fn148 A B h (FinSystem.rel_ne6 _ _)
private theorem boxProd_eq_gt_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (boxProd fun _ : ι => A) = A.pow ι :=
  LatticeSystem.Sub.ext fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans LatticeSystem.Sub.mem_one_iff_eq_gt_mem.symm
private theorem mem_carrierEq_eqPullback_one {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ LatticeSystem.carrierEqAbsExists A B (FinSystem.eqPullbackSelMat h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ boxProd fun _ => A) ⊔ boxProd fun _ => B).1 := by
  rw [boxProd_eq_gt_eq_pow, boxProd_eq_gt_eq_pow, ← NSActOnOne.eqPullback_eq_pow (h := h), NSActOnOne.mem_one_iff_eq_gt_one_mem]
  rfl
theorem aux180 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (fn148 A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ LatticeSystem.carrierEqAbsExists A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ boxProd fun _ => A) ⊔ boxProd fun _ => B).1 :=
  ⟨FinSystem.eqPullbackSelMat h, fun _ _ => mem_carrierEq_eqPullback_one h⟩
def eq52 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (fn148 A B h).Sub ι :=
  (aux180 A B h).choose ι
theorem eq408 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : eq52 A B h ι = FinSystem.eqPullbackSelMat h ι :=
  OrderHom.ext _ _ (funext fun S => LatticeSystemStrictFintypeSubRel.injective_lift (LatticeSystem.Sub.ext fun x =>
    ((aux180 A B h).choose_spec ι S x).trans (mem_carrierEq_eqPullback_one h S x).symm))
theorem dimOf_eq_dimOf_eq_eq (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : FinSystem.dimOf (eq52 A B h ι S) =
    FinSystem.dimOf (M := M) (S ⊓ boxProd fun _ => A) - FinSystem.dimOf (M := M) (S ⊓ boxProd fun _ => B) := by
  rw [eq408, boxProd_eq_gt_eq_pow, boxProd_eq_gt_eq_pow]
  exact FinSystem.dimOf_eqPullback_eq_dimOf h S
theorem surjective6 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (eq52 A B h ι) := by
  rw [eq408]
  exact FinSystem.surjective_eqPullback h
theorem antiAntitone_eq_gt_unit (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : AntiAntitoneStep fun a => eq52 A B h Unit (x.step a) := by
  rw [eq408]
  exact (FinSystem.ofDataUnitOne h x).antiAntitone_step
def theoremSubUnit (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (fn148 A B h).F := (antiAntitone_eq_gt_unit A B h x).unit2
theorem theoremSub_eq_ofData (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : theoremSubUnit A B h x = FinSystem.ofDataUnitOne h x :=
  RFiltration.ext (funext fun a => congrArg (fun r => r (x.step a)) (eq408 A B h Unit))
theorem theoremSub_average_eq_inner_ (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (theoremSubUnit A B h x).average = inner_ (RFiltration.indic A) x - inner_ (RFiltration.indic B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [theoremSub_eq_ofData, ← RFiltration.average_eq_inner__indic_sub_inner__indic]
  exact (congrArg RFiltration.average (NSActOnOne.ofData_eq_pushforward_eqUnit x)).trans (RFiltration.pushforward_average_eq_average _ _ _ _)
theorem dist_theoremSub_le_dist (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (theoremSubUnit A B h x) (theoremSubUnit A B h y) ≤ dist x y := by
  rw [theoremSub_eq_ofData, theoremSub_eq_ofData]
  exact ((FinSystem.lipschitzWith_one_ofData h).dist_le_mul x y).trans_eq (by simp)
theorem app_eq_top (B : M.Sub Unit) :
    ∃ π : AppFintypeSub M (fn148 ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = eq52 ⊤ B le_top ι := by
  refine ⟨{
    app := FinSystem.eqPullbackSelMat le_top
    appEqApp2 S T := FinSystem.eqPullback_eq_eqPullback2 le_top (le_top.trans LatticeSystem.Sub.pow_top_sub_unit_eq_top.ge)
    fintypeMatrix2 t S := FinSystem.eqPullback_map_eq_eqPullback le_top t (le_top.trans LatticeSystem.Sub.pow_top_sub_unit_eq_top.ge)
    subLe {ι} _ S T l := ?_
    appBotEqBot := FinSystem.eqPullback_bot_eq_bot le_top }, fun ι _ => (eq408 ⊤ B le_top ι).symm⟩
  have mono : FinSystem.dimOf (M := M) (T ⊓ B.pow ι) ≤ FinSystem.dimOf (M := M) (S ⊓ B.pow ι) :=
    FinSystem.strictMono_dimOf_sub_imp.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (FinSystem.dimOf_eqPullback_eq_dimOf le_top S) (FinSystem.dimOf_eqPullback_eq_dimOf le_top T)).trans_le ?_
  rw [LatticeSystem.Sub.pow_top_sub_unit_eq_top, inf_top_eq, inf_top_eq]
  linarith
theorem app_bot_eq_boxProd (A : M.Sub Unit) : ∃ π : AppFintypeSub (fn148 A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (eq52 A ⊥ bot_le ι S) = S ⊓ boxProd fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), NSActOnOne.fn216 (FinSystem.eqPullbackSelMat (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [NSActOnOne.eqPullback_eq_pow, LatticeSystem.Sub.bot_sub_unit_pow, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.theoremFintypeImp ⊥ A bot_le).Sub ι), FinSystem.dimOf (NSActOnOne.fn216 T) = FinSystem.dimOf T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := FinSystem.surjective_eqPullback bot_le T
    rw [above, FinSystem.dimOf_eqPullback_eq_dimOf, LatticeSystem.Sub.bot_sub_unit_pow, inf_bot_eq, FinSystem.dimOf_bot_sub_eq, sub_zero]
  refine ⟨{
    app ι _ := ⟨NSActOnOne.fn216 (h := bot_le), fun _ _ => NSActOnOne.le_iff_le5.2⟩
    appEqApp2 := NSActOnOne.eq435
    fintypeMatrix2 t S := (NSActOnOne.map_eq_map11 t S).trans (by rw [LatticeSystem.Sub.bot_sub_unit_pow, sup_bot_eq]; rfl)
    subLe {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    appBotEqBot ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg NSActOnOne.fn216 (FinSystem.eqPullback_bot_eq_bot bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [eq408, boxProd_eq_gt_eq_pow]
    exact above ι S
private theorem dist_theoremSub_out_theoremSub (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (theoremSubUnit A B h.out x) (theoremSubUnit A B h.out y) = dist (RFiltration.eq52 B A x) (RFiltration.eq52 B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [theoremSub_eq_ofData, theoremSub_eq_ofData, RFiltration.dist_pow_eq_integral_pow (RFiltration.eq52 B A x), ← FinSystem.fact_le h.out]
  exact RFiltration.dist_pow_eq_integral_pow _ _
theorem dist_le_dist_theoremSub (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FinSystem.dimOf O ≤ δ →
    dist x y ≤ dist (theoremSubUnit ⊤ O le_top x) (theoremSubUnit ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := NSDistLeDist.dist_le_dist_top x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← dist_theoremSub_out_theoremSub])⟩
theorem theoremSub_smul_eq_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : theoremSubUnit A B h (c • x) = c • theoremSubUnit A B h x := by
  rw [theoremSub_eq_ofData, theoremSub_eq_ofData]
  refine RFiltration.ext (funext fun a => ?_)
  change FinSystem.eqPullbackSelMat h Unit ((c • x).step a) = (c • FinSystem.ofDataUnitOne h x).step a
  simp only [RFiltration.smul_eq11, RFiltration.rescaleBy_step_eq_zero, RFiltration.const_rFiltration_step_eq_le_top_bot, apply_ite (FinSystem.eqPullbackSelMat h Unit), FinSystem.eqPullback_top_eq_top,
    FinSystem.eqPullback_bot_eq_bot, FinSystem.ofData_step_eq_eqPullback]
theorem dist_theoremSub_top_le_top (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FinSystem.dimOf O ≤ δ →
    dist (theoremSubUnit ⊤ O le_top (x ⊞₂ y)) (theoremSubUnit ⊤ O le_top x ⊞₂ theoremSubUnit ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := dist_le_dist_theoremSub x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (NSDistLeDist.dist_pow_le_dist (dist_theoremSub_le_dist ⊤ O le_top) (theoremSub_smul_eq_smul ⊤ O le_top) x y).trans ?_
  have imp2 := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at imp2
  have short := sub_nonneg.2 (dist_theoremSub_le_dist ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def GtZeroExistsZero {I : Type} (𝒰 : Ultrafilter I) {M : I → FinSystem.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux11 A) ≤ ε
def Eq12 {I : Type} {𝒰 : Ultrafilter I} {M : I → FinSystem.{0} K} {N : FinSystem.{0} K} (U : FinSystem.Struct29 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end ProjLine
end CoreLib

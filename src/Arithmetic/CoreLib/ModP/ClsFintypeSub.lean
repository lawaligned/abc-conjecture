module

public import Arithmetic.CoreLib.ModP.ExistsImpIsometry
public import Arithmetic.CoreLib.ModP.GLfin
import Arithmetic.CoreLib.NSEq.DistAuxPowEq
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {G : Type} [Group G]
def Pred31 {I : Type} (𝒰 : Ultrafilter I) {N : I → FinSystem.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux11 A) ≤ ε
structure ClsFintypeSub {I : Type} (𝒰 : Ultrafilter I) (N : I → FinSystem.{0} K) (Ω : FinSystem.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  eq65 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  eq68 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  eqGt25 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  field62 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).pullback t) = (cls κ S).pullback t
  top_eq_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  dimOfEqGt3 : ∀ ι [Fintype ι] S, FinSystem.dimOf (cls ι S) = fn139 𝒰 fun i => FinSystem.dimOf (S i)
  lim : (∀ i, (N i).F) → Ω.F
  stepEq : ∀ x, Pred31 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → FinSystem.{0} K} {M Ω Ω' : FinSystem.{0} K}
private theorem pred_eq_gt_smul {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : Pred31 𝒰 x) : Pred31 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact NSEq18.GtZeroExistsZero.aux406 (.of_forall fun i => by rw [MetricCone.zero_smul']; exact RFiltration.zero_rFiltration_zero)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [RFiltration.smul_aux_mul_eq ht, MetricCone.dist_smul_eq_mul_dist, ← le_div_iff₀' pos]
private theorem aux290 {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem nonempty_clsFintype2 (𝒰 : Ultrafilter I) (N : I → FinSystem.{0} K) (h : ∀ i, (N i).totalOf = 1) :
    ∃ Ω, Nonempty (ClsFintypeSub 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FinSystem.nonempty_struct4 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.eqEq6
    surj _ _ := V.surjective_eqEq
    eq65 _ _ := V.eq65
    eq68 _ _ := V.eq68
    eqGt25 := V.eqGt25
    field62 := V.field62
    top_eq_top _ _ := V.top_eq_top
    dimOfEqGt3 _ _ := V.dimOfEqGt3
    lim := V.eq25
    stepEq _ hx := (V.clsEqEqEqMap_sup'Eq Unit).stepEq hx }⟩⟩
namespace ClsFintypeSub
variable (U : ClsFintypeSub 𝒰 N Ω) (h : ∀ i, (N i).totalOf = 1)
theorem eq_bot_eq_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  ValLattice.eq_bot6 (by simp only [FinSystem.eq_dimOf, U.dimOfEqGt3, FinSystem.dimOf_bot_sub_eq, eq_gt_eq7, le_refl])
private theorem app_iInf_eq_cls : ∃ φ : (LatticeSystem.piProd fun i => (N i).toLatticeSystem).Hom Ω.toLatticeSystem,
    ∀ ι [Fintype ι] S, φ.app ι (LatticeSystem.iInfOneComap S) = U.cls ι S := by
  choose π hπ using fun i => LatticeSystem.app_iInf_eq (N := fun i => (N i).toLatticeSystem) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).appEqApp2 A B)).trans (U.eq68 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_eq_app A B)).trans (U.eq65 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_top_eq_top)).trans (U.top_eq_top ι)
  · exact (congrArg _ (funext fun i => (π i).appBotEqBot)).trans (U.eq_bot_eq_bot ι)
  · exact (congrArg _ (funext fun i => (π i).fintypeMatrix2 t A)).trans (U.eqGt25 t _)
  · exact (congrArg _ (funext fun i => (π i).fintypeMatrix3 t A)).trans (U.field62 t _)
include h in
theorem eq_lim : ∃ V : FinSystem.Struct29 𝒰 N Ω, (∀ ι [Fintype ι] S, V.eqEq6 S = U.cls ι S) ∧
    ∀ x, Pred31 𝒰 x → V.eq25 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.app_iInf_eq_cls
  let V : FinSystem.Struct29 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨LatticeSystem.iInfOneComap S, (hφ ι S).trans hS⟩
      fintypeEq ι _ S A hA := by
        rw [show A = LatticeSystem.iInfOneComap S from LatticeSystem.Sub.ext fun x => (hA x).trans LatticeSystem.mem_iInf_one_iff_eq_gt_mem.symm, hφ, U.dimOfEqGt3]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => RFiltration.ext (funext fun t => ?_)⟩
  rw [U.stepEq x hx, (V.clsEqEqEqMap_sup'Eq Unit).stepEq hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem totalOf : Ω.totalOf = 1 := by
  obtain ⟨V, -⟩ := U.eq_lim h
  exact tendsto_nhds_unique V.tendsto_eq_gt_totalOf (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendsto_eq_gt_inner__inner_ {x y} (hx : Pred31 𝒰 x) (hy : Pred31 𝒰 y) :
    Tendsto (fun i => inner_ (x i) (y i)) 𝒰 (𝓝 (inner_ (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  rw [← lim x hx, ← lim y hy]
  exact (V.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_inner__inner_ hx hy
theorem tendsto_eq_gt_dist2 {x y} (hx : Pred31 𝒰 x) (hy : Pred31 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  rw [← lim x hx, ← lim y hy]
  exact (V.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_dist2 hx hy
theorem tendsto_eq_gt_average2 {x} (hx : Pred31 𝒰 x) : Tendsto (fun i => (x i).average) 𝒰 (𝓝 (U.lim x).average) := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  rw [← lim x hx]
  exact (V.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_average2 hx
theorem eq_gt_eq_gt_eq2 {x y} (hx : Pred31 𝒰 x) (hy : Pred31 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  obtain ⟨isValidImpAbsSome, e⟩ := (V.clsEqEqEqMap_sup'Eq Unit).eq_gt_eq_gt_eq2 hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ isValidImpAbsSome]
theorem eq_gt_smul2 (t : ℝ≥0) {x} (hx : Pred31 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  obtain ⟨isValidImpAbsSome, e⟩ := (V.clsEqEqEqMap_sup'Eq Unit).eq_gt_smul2 hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ isValidImpAbsSome]
theorem eq_gt_aux_eq_aux (A : ℝ≥0) {x} (hx : Pred31 𝒰 x) : U.lim (fun i => (x i).aux11 A) = (U.lim x).aux11 A := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  rw [← lim x hx, ← lim _ (NSEq18.GtZeroExistsZero.aux406 (.of_forall fun i => RFiltration.aux323 (x i) A))]
  exact (V.clsEqEqEqMap_sup'Eq Unit).eq_gt_aux_eq_aux hx A
private theorem pred_eq_gt_absZero {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, Pred31 𝒰 (x n)) (n : ℕ) :
    Pred31 𝒰 (fun i => absZeroEq7 (fun k => x k i) n) ∧
      U.lim (fun i => absZeroEq7 (fun k => x k i) n) = absZeroEq7 (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [absZeroEq7, geodPt_eq_one_sub_toNNReal_smul_toNNReal _ _ ht]
    refine ⟨NSEq18.GtZeroExistsZero.box (pred_eq_gt_smul _ ih.1) (pred_eq_gt_smul _ (hx _)), ?_⟩
    rw [U.eq_gt_eq_gt_eq2 h (pred_eq_gt_smul _ ih.1) (pred_eq_gt_smul _ (hx _)), U.eq_gt_smul2 h _ ih.1, U.eq_gt_smul2 h _ (hx _), ih.2]
theorem pred_eq_gt_eq {x : ℕ → ∀ i, (N i).F} (hx : Pred31 𝒰 (x 0)) (he : ∀ i, ExistsImpIsometry fun n => x n i)
    (hl : ∀ n i, (x n i).lawOn = (x 0 i).lawOn) (h6 : ExistsImpIsometry fun n => U.lim (x n)) :
    Pred31 𝒰 (fun i => eq16 fun n => x n i) ∧ U.lim (fun i => eq16 fun n => x n i) = eq16 fun n => U.lim (x n) := by
  have mean := U.pred_eq_gt_absZero h fun n => RFiltration.GtZeroExistsZero.aux461 hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.eq_lim h
  obtain ⟨B, hB⟩ := (((V.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_nrm2 hx).pow 2).isBoundedUnder_le
  have mulSubOne2 : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (absZeroEq7 (fun k => x k i) n) (eq16 fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).dist_absZero_pow_le_dist_zero_pow n).trans ?_)
    gcongr
    linarith [(he i).dist_pow_eq_nrm 0, sq_nonneg (nrm (eq16 fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have isValidImpAbsSome : Pred31 𝒰 fun i => eq16 fun n => x n i := RFiltration.GtZeroExistsZero.aux474 fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (mulSubOne2 n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨isValidImpAbsSome, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) h6.tendsto6⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendsto_eq_gt_dist2 h (mean n).1 isValidImpAbsSome) (mulSubOne2 n)
theorem app_eq7 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, SysAction (Γ i) (N i)) :
    ∃ a : SysAction G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.eq_lim h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.app_eq7 (G := fun i => Γ i) fun i => ⟨(b i).toSysAction, (b i).dimOf⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.surjective_eqEq S
    rw [hB, hB]
    exact V.eq405 (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.dimOf (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.eq405 ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem eq_and2 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FinSystem.FintypeSubImp M (N i)) :
    ∃ D : FinSystem.FintypeSubImp M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).eq53 ι S) → D.eq53 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).unit2 x) →
        Pred31 𝒰 y ∧ D.unit2 x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.eq_lim h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.eqEq6 S ≤ V.eqEq6 T := fun e =>
    inf_eq_left.1 ((V.eq65 _ _).symm.trans (V.eq405 (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.eqEq6 S = V.eqEq6 T := fun e =>
    V.eq405 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => aux290 s fun i hi => (d i hi).eq53 ι A
  let D : FinSystem.FintypeSubImp M Ω :=
    { eq53 ι _ := ⟨fun A => V.eqEq6 (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).eq53 ι).mono hAB⟩
      dimOfEqDimOf ι _ A := (V.dimOfEqGt3 _).trans ((eq346 (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).dimOfEqDimOf])).trans (eq_gt_eq7 _))
      top_eq ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).top_eq ι)).trans V.top_eq_top
      map_le t A := (V.eqGt25 t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.field62 t _).le
      field86 A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).field86]).trans (V.eqEq_eq_gt_oplus _ _) }
  have eq53 : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).eq53 ι S) →
      D.eq53 ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, eq53, fun x y e => ?_⟩
  have isValidImpAbsSome : Pred31 𝒰 y := RFiltration.GtZeroExistsZero.gtZero15 (μ := x.lawOn) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, unit_lawOn_eq_lawOn])
  refine ⟨isValidImpAbsSome, RFiltration.ext (funext fun t => ?_)⟩
  rw [U.stepEq y isValidImpAbsSome, (D.unit2 x).left]
  exact biInf_congr fun r _ => eq53 Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem app_eq9 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toLatticeSystem.Hom (N i).toLatticeSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := N i) ((φ i hi).app ι S) = FinSystem.dimOf S) :
    ∃ Φ : M.toLatticeSystem.Hom Ω.toLatticeSystem, ∀ ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := Ω) (Φ.app ι S) = FinSystem.dimOf S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.eq_lim h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.eqEq6 S = V.eqEq6 T := fun e =>
    V.eq405 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => aux290 (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.eqEq6 (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, LatticeSystem.Hom.appEqApp2]).trans (V.eq68 _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, LatticeSystem.Hom.app_eq_app]).trans (V.eq65 _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_top_eq_top).trans V.top_eq_top
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).appBotEqBot).trans V.eq_bot_eq_bot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).fintypeMatrix2]).trans (V.eqGt25 t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).fintypeMatrix3]).trans (V.field62 t _)
  · exact (V.dimOfEqGt3 _).trans ((eq346 (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (eq_gt_eq7 _))
private theorem unit_eq_gt_unit2 (U' : ClsFintypeSub 𝒰 N' Ω') (d : ∀ i, FinSystem.FintypeSubImp (N i) (N' i)) (D : FinSystem.FintypeSubImp Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.eq53 ι (U.cls ι S) = U'.cls ι fun i => (d i).eq53 ι (S i)) {x} (hx : Pred31 𝒰 x) :
    D.unit2 (U.lim x) = U'.lim fun i => (d i).unit2 (x i) := by
  obtain ⟨V, cls, lim⟩ := U.eq_lim h
  obtain ⟨V', cls', lim'⟩ := U'.eq_lim fun i => (totalOf_eq_totalOf2 (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (RFiltration.GtZeroExistsZero.aux461 hx (.of_forall fun i => unit_lawOn_eq_lawOn (d i) (x i)))]
  exact V.unit_eq_gt_unit2 V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem unit_lim_eq_lim_of_exists_fintypeSub (U' : ClsFintypeSub 𝒰 N' Ω') (d : ∀ i, FinSystem.FintypeSubImp (N i) (N' i)) :
    ∃ D : FinSystem.FintypeSubImp Ω Ω', (∀ ι [Fintype ι] S, D.eq53 ι (U.cls ι S) = U'.cls ι fun i => (d i).eq53 ι (S i)) ∧
      ∀ x, Pred31 𝒰 x → D.unit2 (U.lim x) = U'.lim fun i => (d i).unit2 (x i) := by
  obtain ⟨V, cls, -⟩ := U.eq_lim h
  obtain ⟨V', cls', -⟩ := U'.eq_lim fun i => (totalOf_eq_totalOf2 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.eq_and2 V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.unit_eq_gt_unit2 h U' d D hD hx⟩
end ClsFintypeSub
theorem Pred31.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).totalOf = 1) (hx : Pred31 𝒰 x) (hy : Pred31 𝒰 y) :
    Pred31 𝒰 fun i => x i ⊞₂ y i := NSEq18.GtZeroExistsZero.box hx hy
theorem Pred31.const (x : M.F) : Pred31 𝒰 (N := fun _ => M) fun _ => x :=
  RFiltration.GtZeroExistsZero.gtZero15 (.of_forall fun _ => rfl)
theorem Pred31.aux461 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : Pred31 𝒰 x) (h : ∀ i, (y i).lawOn = (x i).lawOn) :
    Pred31 𝒰 y := RFiltration.GtZeroExistsZero.aux461 hx (.of_forall h)

structure ExtClsFintypeEqGtClsFintype (𝒰 : Ultrafilter I) (S T : Struct62 K G) extends Ext S T where
  U : ClsFintypeSub 𝒰 (fun _ => S.src.M) T.src.M
  U' : ClsFintypeSub 𝒰 (fun _ => S.tgt.M) T.tgt.M
  fintypeAppEq : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  fintypeAppEqClsEq : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  eq53 : ∀ ι [Fintype ι] A, T.d.eq53 ι (U.cls ι A) = U'.cls ι fun n => S.d.eq53 ι (A n)
private theorem unit_eq_lim_eq {O : Struct25 K G} {b : SysAction G Ω} (U : ClsFintypeSub 𝒰 (fun _ => O.M) Ω) (i : HomTov747052DimOf O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.unit2 x = U.lim fun _ => x := by
  refine RFiltration.ext (funext fun t => ?_)
  rw [U.stepEq _ (Pred31.const x), (i.unit2 x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem fintype_app_eq_cls (𝒰 : Ultrafilter I) (O : Struct25 K G) :
    ∃ (P : Struct25 K G) (U : ClsFintypeSub 𝒰 (fun _ => O.M) P.M) (i : HomTov747052DimOf O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.totalOf = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := nonempty_clsFintype2 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.app_eq7 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.app_eq9 one Set.univ univ_mem (fun _ _ => LatticeSystem.Hom.fn177 _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.totalOf one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem nonempty_extCls (𝒰 : Ultrafilter I) (S : Struct62 K G) : ∃ T, Nonempty (ExtClsFintypeEqGtClsFintype 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := fintype_app_eq_cls 𝒰 S.src
  obtain ⟨P', U', i', x2, act'⟩ := fintype_app_eq_cls 𝒰 S.tgt
  obtain ⟨D, eq53, unit2⟩ := U.unit_lim_eq_lim_of_exists_fintypeSub (fun _ => S.src.one) U' fun _ => S.d.toFintypeSubImp
  have field157 : ∀ g ι [Fintype ι] A, D.eq53 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.eq53 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', eq53, S.d.field157]
  refine ⟨⟨P, P', ⟨D, field157⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, x2, act, act', eq53⟩⟩⟩
  rw [unit_eq_lim_eq U i diag, unit_eq_lim_eq U' i' x2]
  exact unit2 _ (Pred31.const x)
namespace ExtClsFintypeEqGtClsFintype
variable {S T : Struct62 K G} (E : ExtClsFintypeEqGtClsFintype 𝒰 S T)
theorem unit_eq_lim_eq2 (x) : E.i.unit2 x = E.U.lim fun _ => x := unit_eq_lim_eq E.U E.i E.fintypeAppEq x
theorem unit_eq_lim_eq_gt (x) : E.i'.unit2 x = E.U'.lim fun _ => x := unit_eq_lim_eq E.U' E.i' E.fintypeAppEqClsEq x
theorem unit_eq_gt_unit3 (g) {x} (hx : Pred31 𝒰 x) : T.src.a.unit2 g (E.U.lim x) = E.U.lim fun n => S.src.a.unit2 g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.eq_lim fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.unit2 g (x n)) (hx.aux461 fun n => FinSystem.lawOn_eq_lawOn7 _ _ (x n))]
  exact V.unit_eq_gt_unit3 (b := ⟨T.src.a.toSysAction, T.src.a.dimOf⟩) (fun _ => S.src.a.dimOf g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem unit_lim_eq_lim {x} (hx : Pred31 𝒰 x) : T.d.unit2 (E.U.lim x) = E.U'.lim fun n => S.d.unit2 (x n) :=
  E.U.unit_eq_gt_unit2 (fun _ => S.src.one) E.U' (fun _ => S.d.toFintypeSubImp) T.d.toFintypeSubImp E.eq53 hx
end ExtClsFintypeEqGtClsFintype

end CoreLib.ModP

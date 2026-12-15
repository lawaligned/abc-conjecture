module

public import Arithmetic.CoreLib.NSAbsFinEq.Dense
import Arithmetic.CoreLib.NSAbsFinEq.InnerOneLeEqGt
import Arithmetic.CoreLib.NSAbsFinEq.PiLpEqGt
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone NSMemAbsEq
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

section EqEq
variable (u : ℕ → ℕ)
private abbrev fn242 (i : ℕ) : Struct62 S.A := eq9 S.A (u i)

variable {S u}
private def CoordOfEqOne (q : ∀ i, PiLpEqGt S.A (u i)) (n : S.impDefSumMem) : Prop := ∀ i ℓ, (q i).coordOf ℓ = n i ℓ.1

private theorem CoordOfEqOne.sumMem_eq_abs_one {q q' : ∀ i, PiLpEqGt S.A (u i)} {n n' : S.impDefSumMem} (h : CoordOfEqOne q n) (h' : CoordOfEqOne q' n')
    (i : ℕ) : S.sumMemLog u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [NSAbsDivLam.abs_one_div_lam, div_pow, PiLpEqGt.dist_pow_eq_integral_pow, sumMemLog, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', fn253]
  ring

private theorem CoordOfEqOne.aux319 {q : ∀ i, PiLpEqGt S.A (u i)} {n : S.impDefSumMem} (h : CoordOfEqOne q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ fn191 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEqGt.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEqGt.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, fn253]
  ring

private theorem coordOf_eq_gt_eqEq : CoordOfEqOne (S := S) (u := u) (fun _ => .eqEq16) fun _ _ => PosPath.o := fun _ _ => rfl

private theorem CoordOfEqOne.eqZero6 {q : fn153 S (S.fn242 u)} {n : S.impDefSumMem} (h : CoordOfEqOne q.val n)
    (fn269 : ∀ i ℓ, (S.A.pl ℓ).fn269 (n i ℓ) = 0) : S.EqZeroAndExistsFilter u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨fn269, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.sumMem_eq_abs_one coordOf_eq_gt_eqEq]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem EqZeroAndExistsFilter.aux421 {n : S.impDefSumMem} (h : S.EqZeroAndExistsFilter u n) : ∃ q : fn153 S (S.fn242 u), CoordOfEqOne q.val n := by
  obtain ⟨fn269, C, hC⟩ := h
  have coords : CoordOfEqOne (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => fn269 i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.sumMem_eq_abs_one coordOf_eq_gt_eqEq] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def eqZeroEqEqTheorem (n : S.impDefSumMem) : ZeroEq S (S.fn242 u) :=
  if h : S.EqZeroAndExistsFilter u n then separationQuotientBddExistsNamespace.mk h.aux421.choose else separationQuotientBddExistsNamespace.mk fn153.eqEq16

private theorem CoordOfEqOne.eqZero_eq3 {q : fn153 S (S.fn242 u)} {n : S.impDefSumMem} (h : CoordOfEqOne q.val n) (hn : S.EqZeroAndExistsFilter u n) :
    eqZeroEqEqTheorem n = separationQuotientBddExistsNamespace.mk q := by
  rw [eqZeroEqEqTheorem, dite_eq_left hn]
  exact separationQuotientBddExistsNamespace.eq136 (.of_forall fun i => PiLpEqGt.ext fun ℓ => (hn.aux421.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem coordOf_eq_and_eq (q : ∀ i, PiLpEqGt S.A (u i)) :
    ∃ n : S.impDefSumMem, CoordOfEqOne q n ∧ ∀ i ℓ, (S.A.pl ℓ).fn269 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ fn191 (u i) then (q i).coordOf ⟨ℓ, h⟩ else PosPath.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).one_coordOf_eq_zero ⟨ℓ, h⟩, (S.A.pl ℓ).eq_zero109]

private theorem surjExists_eqZero (H : ∀ᶠ i in (R.U : Filter ℕ), (S.fn242 u i).Struct52) :
    SurjExistsAnd u (eqZeroEqEq H) eqZeroEqEqTheorem where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
    obtain ⟨n, h, fn269⟩ := coordOf_eq_and_eq q.val
    exact ⟨n, h.eqZero6 fn269, h.eqZero_eq3 (h.eqZero6 fn269)⟩
  field150 n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.aux421
    obtain ⟨q', h'⟩ := hn'.aux421
    rw [h.eqZero_eq3 hn, h'.eqZero_eq3 hn']
    exact ((separationQuotientBddExistsNamespace.tendsto_eq_gt_dist2 q q').pow 2).congr fun i => (h.sumMem_eq_abs_one h' i).symm
  projectiveVarietiesEqZeroImp g n hn := by
    obtain ⟨q, h⟩ := hn.aux421
    have h' : CoordOfEqOne (q.eqEq9 g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.eqZero6 fun i ℓ => (S.A.smul_eq_smul_eq ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.eqZero_eq3 hn, h'.eqZero_eq3 hn']
    exact smul_eq9 g q
  structOneImp x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : CoordOfEqOne (eqGtTheoremTheoremExistsEq H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).eq55 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.eqZero6 fun i ℓ => ((S.A.pl ℓ).of_dist_le _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.eqZero_eq3 hn]
    exact (congrArg (theoremExistsFilter H) e).trans (theoremExists_eq_eqGt H ⟨y, b⟩)
  structOneImpEqZeroImp x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.aux421
    rw [h.eqZero_eq3 hn]
    change Tendsto _ _ (𝓝 (eqGtDivLamPow x.1 (separationQuotientBddExistsNamespace.mk q)))
    rw [e]
    exact (tendsto_eq_gt_div14 H ⟨y, b⟩ q).congr fun i => (h.aux319 (y i) i).symm
end EqEq

theorem struct_and_surjExists (u : ℕ → ℕ) :
    ∃ v : S.MetricSpaceConvexityMulAction, ∃ pt : S.impDefSumMem → v.B, (fn3.fin u).IsValid R → v.Struct52 ∧ SurjExistsAnd u v pt := by
  by_cases h : (fn3.fin u).IsValid R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.fn242 u i).Struct52 := h.1.mono fun i hi => struct62 S.A hi
    exact ⟨eqZeroEqEq H, eqZeroEqEqTheorem, fun _ => ⟨eqZero_struct H, surjExists_eqZero H⟩⟩
  · let : Convexity PUnit := { exists3 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, field5 := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end ImpImp5

end CoreLib.NSAbsFinEq

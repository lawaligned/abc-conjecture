module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.JetTheory.SmulFrobLimitEqFrobLimit
public import Arithmetic.CoreLib.ModP.SingleZeroAdd
public import Arithmetic.CoreLib.ModP.MemClosureAbs
import Arithmetic.CoreLib.ModP.IsUniformPairedZeroOne

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSPlane
open MetricCone Convexity ModP NSLineZeroEq
variable {p : ℕ} [Fact p.Prime]

open Classical in
def zeroZModOnePoint (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def zero4 {α : Type} (a b c : α) (v : OnePoint (Fbar p)) : α :=
  if v = ((0 : Fbar p) : OnePoint (Fbar p)) then a else if v = ((1 : Fbar p) : OnePoint (Fbar p)) then b else c

theorem ptEmb_eq_zero_zMod_eq_zero : ptEmb (K := Fbar p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : Fbar p) : OnePoint (Fbar p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (Fbar p)))
theorem ptEmb_eq_one_zMod_eq_one : ptEmb (K := Fbar p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : Fbar p) : OnePoint (Fbar p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (Fbar p)))
theorem zeroFbar_eq_zeroZ_map : zeroFbarOnePoint p = (zeroZModOnePoint p).map (ptEmb p) := by
  classical
  rw [zeroFbarOnePoint, zeroZModOnePoint, Finset.map_insert, Finset.map_insert, Finset.map_singleton, ptEmb_eq_zero_zMod_eq_zero, ptEmb_eq_one_zMod_eq_one]
  congr
theorem zeroZ_card_eq : (zeroZModOnePoint p).card = 3 := by
  classical
  rw [zeroZModOnePoint, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem sum_mem_zeroFbar_zero {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ zeroFbarOnePoint p, zero4 a b c v = a + b + c := by
  classical
  rw [zeroFbarOnePoint, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [zero4]
abbrev oneVariableModPSystem (j : ℕ) (s : OnePoint (ZMod p)) : Vec p := NSLineZeroEq.fn300 (1 : fn85 p j) s

variable {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} [W.IsDense]

def Pred8 (O : FinSystemVecNe D η l G) (g : fn85 p j) (γ : ℝ → ℝ≥0) (w : Vec p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ AtTopAndInner_ G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.eq53 u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (absEqGt g 1) ⊞₂ w.2.1 • O.G' (absEqGt g 0)

def Plane2 (g : fn85 p j) : Prop := NSFn2.Struct14 g {0, 1} = NSFn2.Struct14 1 {0, 1}

variable {O : FinSystemVecNe D η l G} (h : ModP.Struct39 p η l) (hG : And3 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : OmegaImpZMod W (j + 1)}
  {g : fn85 p j}
include h hG

theorem pred_mapRange_absEq_zero (hq : O.Lift c γ q) (g : fn85 p j) : Pred8 O g γ (mapRangePDigitZero (absEqGt g 0), c, 0) (q (linFormEvensAbbrev (absEqGt g 0))) :=
  ⟨NSAbsEqEq.mapRange_absEq_ne_zero g 0, by simpa using hq.atTop2 h hG g 0, by
    rw [hq.linForm_eq_smul_mapRange h hG (NSAbsEqEq.mapRange_absEq_ne_zero g 0), MetricCone.zero_ge_zero_smul, zero_eq, eq70]⟩
theorem pred_mapRange_absEq_one (hq : O.Lift c γ q) (g : fn85 p j) : Pred8 O g γ (mapRangePDigitZero (absEqGt g 1), 0, c) (q (linFormEvensAbbrev (absEqGt g 1))) :=
  ⟨NSAbsEqEq.mapRange_absEq_ne_zero g 1, by simpa using hq.atTop2 h hG g 1, by
    rw [hq.linForm_eq_smul_mapRange h hG (NSAbsEqEq.mapRange_absEq_ne_zero g 1), MetricCone.zero_ge_zero_smul, zero_eq, eq70]⟩

theorem eq_one13 (hg : Plane2 g) : V' O g = V' O 1 := by
  rw [V', V', NSFn2.absEq_eq_bigSum O h hG g zero_ne_one, NSFn2.absEq_eq_bigSum O h hG 1 zero_ne_one, bigSum_eq_bigSum7 h hG g 1 _ _ hg]
theorem atTop_singleZero_iff_atTop (hg : Plane2 g) {u : W.M.F} : AtTopAndInner_ G g (singleZeroAdd c) u ↔ AtTopAndInner_ G 1 (singleZeroAdd c) u := by
  rw [singleZeroAdd, ← NSFn2.sumMem_eq_single_add zero_ne_one]
  exact ⟨NSFn2.atTop_sumMem h hG hg, NSFn2.atTop_sumMem h hG hg.symm⟩

theorem pred_oneVariable_eq_gt (hq : O.Lift c γ q) (hg : Plane2 g) (s) :
    Pred8 O g γ (oneVariableModPSystem j s, c, c) (fn220 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, eq53⟩ := atTop_singleZero_eq_gt h hG hq 1 s
  have d := ne_zero44 (1 : fn85 p j) s
  refine ⟨d, (atTop_singleZero_iff_atTop h hG hg).2 mem, ?_⟩
  rw [eq53, ← eq_one13 h hG hg, (one_one2 O h hG g).shift (pred74 O h hG g hq.field44 d).1]

def frobLimitEqGt (O : FinSystemVecNe D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (Fbar p)) : O.T.N.F :=
  frobLimit p (zeroFbarOnePoint p) (fun v => O.Z.F γ (zero4 (oneVariableModPSystem j (0 : ZMod p)) (oneVariableModPSystem j (1 : ZMod p)) (oneVariableModPSystem j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem frobLimit_ptEmb_eq_one (s : OnePoint (ZMod p)) : frobLimitEqGt O γ (ptEmb p s) = fn126 O γ 1 (zeroZModOnePoint p) s := by
  rw [frobLimitEqGt, zeroFbar_eq_zeroZ_map, frobLimit_map_ptEmb_eq_eqGt_eq_gt]
  refine eqGt_eq_eqGt8 _ s fun v fn94 => congrArg _ ?_
  simp only [zeroZModOnePoint, Finset.mem_insert, Finset.mem_singleton] at fn94
  rcases fn94 with rfl | rfl | rfl
  · simp [zero4, ptEmb_eq_zero_zMod_eq_zero]
  · simp [zero4, ptEmb_eq_one_zMod_eq_one]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem aux46 (hγ : AdmissibleWt p γ) (hg : Plane2 g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ powMulAddPowAdd : W.M.F}
    (h₀ : Pred8 O g γ (oneVariableModPSystem j (0 : ZMod p), a₀, b₀) u₀) (h₁ : Pred8 O g γ (oneVariableModPSystem j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : Pred8 O g γ (oneVariableModPSystem j OnePoint.infty, a₂, b₂) powMulAddPowAdd) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (Fbar p)} (hs : s ∉ zeroFbarOnePoint p ∨ ∃ t, ptEmb p t = s) :
    frobLimit p (zeroFbarOnePoint p) (eqZeroFbar u₀ u₁ powMulAddPowAdd) s ∈ closureAbsExistsTheoremModPSystem G 1 ∧
      O.eq53 (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar u₀ u₁ powMulAddPowAdd) s) = frobLimitEqGt O γ s ⊞₂ e • V' O 1 := by
  have T := one_one2 O h hG g
  set d : OnePoint (Fbar p) → Vec p := zero4 (oneVariableModPSystem j (0 : ZMod p)) (oneVariableModPSystem j (1 : ZMod p)) (oneVariableModPSystem j OnePoint.infty)
  have all : ∀ v, Pred8 O g γ (d v, zero4 a₀ a₁ a₂ v, zero4 b₀ b₁ b₂ v) (eqZeroFbar u₀ u₁ powMulAddPowAdd v) := fun v => by
    simp only [d, zero4, eqZeroFbar]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ zeroFbarOnePoint p) => (all v).2.1
  have aux25 := fun v => pred74 O h hG g hγ (all v).1
  constructor
  · have := atTop_sum_mem_frobLimit h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, sum_mem_zeroFbar_zero, sum_mem_zeroFbar_zero, ha, hb] at this
    exact AtTopAndInner_.mem_closureAbs2 ((atTop_singleZero_iff_atTop h hG hg).1 this)
  have bot : O.eq53 (frobLimit p (zeroFbarOnePoint p) (eqZeroFbar u₀ u₁ powMulAddPowAdd) s) =
      frobLimit p (zeroFbarOnePoint p) (fun v => O.eq53 (eqZeroFbar u₀ u₁ powMulAddPowAdd v)) s := by
    rw [zeroFbar_eq_zeroZ_map] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [frobLimit_map_ptEmb_eq_frobLimit_map_ptEmb h hG O zeroZ_card_eq.ge mem hs, frobLimit_map_ptEmb_eq2 h hG O mem t]
  rw [bot, frobLimit_eq_frobLimit2 p _ _ _ s fun v _ => (all v).2.2,
    frobLimit_eq_eq_gt2 T.n₀'EqZero fun v _ => MetricCone.Struct39.box T.n₀'EqZero (aux25 v).1 (T.keep.smul _),
    frobLimit_eq_eq_gt2 T.field78 fun v _ => (aux25 v).2, sum_mem_zeroFbar_zero, sum_mem_zeroFbar_zero, ha, hb, ← eq_one13 h hG hg,
    ← T.shift (struct_frobLimit T.n₀'EqZero (fun v _ => (aux25 v).1) s)]
  rfl

end CoreLib.JetTheory.NSPlane

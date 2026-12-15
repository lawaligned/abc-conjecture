import Arithmetic.ExplicitBounds.ZeroZero.PredStepAbsFalseOne
import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard
import Arithmetic.ExplicitBounds.ZeroZero.AndLevelAbsEqSmulIff
import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.CoreLib.NSMemAnd.RelInclOfWindow

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem spread_le_spread_add_spread {L : Type*} [Lattice L] [ModularVal L] (a a' b b' : L) :
    ModularVal.spread (a ⊔ a') (b ⊔ b') ≤ ModularVal.spread a b + ModularVal.spread a' b' := by
  have right := ModularVal.spread_le_spread7 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ModularVal.le_add18 (a ⊔ a') (b ⊔ a') (b ⊔ b'), ModularVal.spread_le_spread7 a b a']

private theorem spread_le_spread_add_spread2 {L : Type*} [Lattice L] [ModularVal L] (a a' b b' : L) :
    ModularVal.spread (a ⊓ a') (b ⊓ b') ≤ ModularVal.spread a b + ModularVal.spread a' b' := by
  have right := ModularVal.spread_le_spread4 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ModularVal.le_add18 (a ⊓ a') (b ⊓ a') (b ⊓ b'), ModularVal.spread_le_spread4 a b a']

private theorem mul_add_mul_div {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}
    (h : K.LeZeroLt) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have x3 := h.mul_pow_le_pow2 (i := 9) (j := 20) (by norm_num)
  have hQ := h.zero_lt_pow3 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.zero_le40
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.zeroLeMulThreshold.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.zero_lt17, h.zero_lt_pow3 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace PrimesFrameDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimesFrameDep K dep τ}

theorem Pred46.mono (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {T : A.M.Sub Unit}
    {U : primesImpOmega A n (bool dep)} {ϱ arg38 : ℝ} {c c' : ℕ} (hT : a.Pred46 T U ϱ c)
    (h9 : ϱ ≤ arg38) (hc : c ≤ c') : a.Pred46 T U arg38 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := oneLe15
  obtain ⟨h6, h8, x2⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨h6, h8.trans (mul_le_mul_of_nonneg_right hc' h.zero_lt17.le),
    hmono K.level _ _ _ _ x2 (mul_le_mul_of_nonneg_right hc' h.zero_le40)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h9⟩⟩

private theorem Pred46.pred_eq_gt_add (h : K.LeZeroLt) {T T' : A.M.Sub Unit}
    {U U' : primesImpOmega A n (bool dep)} {ϱ arg38 : ℝ} {c c' : ℕ} (hT : a.Pred46 T U ϱ c)
    (hT' : a.Pred46 T' U' arg38 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.Pred46 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + arg38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.Pred46 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + arg38 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := oneLe15
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := NSFinsetPrimesImp.globalSystem106
  obtain ⟨h6, h8, x2⟩ := hT
  obtain ⟨x3, x4, x5⟩ := hT'
  obtain ⟨-, hi, x6, x7⟩ := hI A d T T' h6 x3
  have hD := h.zero_lt17
  have h9 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.relInclOfToReal P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.relInclOfToReal P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.relInclOfToReal P T T' :=
      (CoreLib.NSMemAnd.summable_primes_eq_gt2 d h6 x3).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold NSFinsetPrimesImp.sumPrimesLog at hi
    simp only [mul_comm (A.relInclOfToReal _ T T')]
    linarith
  have x8 := hsum K.level (fun P => A.relInclOfToReal P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.zero_lt_pow3 60; positivity) h9
  have x9 := hand K.level _ _ _ _ (hand K.level _ _ _ _ x2 x5) x8
  have h10 : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [mul_add_mul_div h hc]
  refine ⟨⟨GlobalSystem.struct42 h6 x3, ?_, hmono K.level _ _ _ _ x9 h10
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨GlobalSystem.struct43 h6 x3, ?_, hmono K.level _ _ _ _ x9 h10
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' h6 x3).1, spread_le_spread_add_spread (A.red P T) (A.red P T') (U P E) (U' P E),
      ModularVal.le_add18 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' h6 x3).2, spread_le_spread_add_spread2 (A.red P T) (A.red P T') (U P E) (U' P E),
      ModularVal.le_add18 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem Pred46.aux20 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {T T' : A.M.Sub Unit}
    {U U' : primesImpOmega A n (bool dep)} {ϱ arg38 : ℝ} {c c' : ℕ} (hT : a.Pred46 T U ϱ c)
    (hT' : a.Pred46 T' U' arg38 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.Pred46 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + arg38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.pred_eq_gt_add h hT' hc).1

theorem Pred46.aux41 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {T T' : A.M.Sub Unit}
    {U U' : primesImpOmega A n (bool dep)} {ϱ arg38 : ℝ} {c c' : ℕ} (hT : a.Pred46 T U ϱ c)
    (hT' : a.Pred46 T' U' arg38 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.Pred46 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + arg38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.pred_eq_gt_add h hT' hc).2

private theorem Pred46.pred_eval_eq_gt (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primesImpOmega A n (bool dep)) (ϱ : ℝ) (c : ℕ) (x : Term α)
    (hx : x.AllAtoms fun i => a.Pred46 (f i) (U i) ϱ c) (hw : numAtoms x * (c + 1) ≤ K.Q ^ 9) :
    a.Pred46 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (numAtoms x * ϱ + ((numAtoms x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (numAtoms x * (c + 1) - 1) := by
  induction x with
  | atom i => exact Pred46.mono h hs hx (by simp [numAtoms]) (by simp [numAtoms])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (JetTheory.TransferProp.one_le_numAtoms x)
    have hwy := Nat.mul_le_mul_right (c + 1) (JetTheory.TransferProp.one_le_numAtoms y)
    change (numAtoms x + numAtoms y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).pred_eq_gt_add h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [numAtoms]; push_cast; ring
    · simp only [numAtoms]; rw [add_mul]; omega

theorem Pred46.eval (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primesImpOmega A n (bool dep)) (ϱ : ℝ) (c : ℕ) (x : Term α)
    (hx : x.AllAtoms fun i => a.Pred46 (f i) (U i) ϱ c) (hw : numAtoms x * (c + 1) ≤ K.Q ^ 9) :
    a.Pred46 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (numAtoms x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (numAtoms x * (c + 1)) := by
  refine (Pred46.pred_eval_eq_gt h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ numAtoms x := by exact_mod_cast JetTheory.TransferProp.one_le_numAtoms x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem Pred46.spread_le_mul_add (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    {T T' : A.M.Sub Unit} {U : primesImpOmega A n (bool dep)} {ϱ arg38 : ℝ} {c c' : ℕ}
    (hT : a.Pred46 T U ϱ c) (hT' : a.Pred46 T' U arg38 c') (hc : c + c' ≤ K.Q ^ 9) :
    ModularVal.spread T T' ≤ 2 * (ϱ + arg38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.pred_eq_gt_add h hT' hc
  obtain ⟨B₃, x3, h₃⟩ := (LevelDefImp.eqGt_level_zero_and (Z' := a.frame) h 1 a.locAnd (fun α => (a.size α).2)
    (card_depBool_dep_le_pow_and_card h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    fintypeImp39
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.mul_pow_le_pow3 (i := 9) (j := 60) (by norm_num)
    have := h.one_le_pow4 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, x4, x5⟩ : ∃ P ∈ K.level.fn268, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! x6
    have hcard : (K.level.fn268.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => x6 P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.le_mul_pow_mul_and, mul_le_mul_of_nonneg_right h2 h.zero_le40]
  obtain ⟨E, hE⟩ := h₃ P x4 fun hB => x5 (by simp [hB])
  have h9 := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.zeroLtAnd.1])
  have hd₁ := (h₁ P x4 fun hB => x5 (by simp [hB])).2 E h9
  have hd₂ := (h₂ P x4 fun hB => x5 (by simp [hB])).2 E h9
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := ModularVal.abs_sub_abs_le3 (A.red P (T ⊔ T')) (U P E)
  have v₂ := ModularVal.abs_sub_abs_le3 (A.red P (T ⊓ T')) (U P E)
  rw [show ModularVal.val (A.red P (T ⊔ T')) = ModularVal.val (T ⊔ T') from A.fintypeSubDimOfEq P _, abs_le] at v₁
  rw [show ModularVal.val (A.red P (T ⊓ T')) = ModularVal.val (T ⊓ T') from A.fintypeSubDimOfEq P _, abs_le] at v₂
  change ModularVal.val (T ⊔ T') - ModularVal.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem RepStructDep.andLevel_absEq_dep_frame (h : K.LeZeroLt) (V : a.RepStructDep) {g : RenamingGroup} {z : ι → ℤ}
    {s t : Struct4 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : Pred48 (permuteDefUpdateEq g a.frame) (G.absEqGt dep z a.frame) K.π) :
    K.AndLevelMul (G.absEqGt dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.fn171 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.locAnd.1).andLevel2 (i := 99) h hoff).mono h
    (h.le256 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem RepStructDep.pred_appUnit_rep_step (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (V : a.RepStructDep) {g : RenamingGroup} {z : ι → ℤ} {s t : Struct4 dep → ℝ≥0} (l : ℤ) (hw : LeOneAnd s t)
    (hy : K.AndLevelMul (G.absEqGt dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.fn171 52) 90 1) :
    a.Pred46 (NSGlobalSystemDegree.appUnitDef A g ((V.rep s t).step l)) (a.absFalseDepStep z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.pred_step_absFalse_one h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem RepStructDep.pred_appUnit_rep_step_absFalse_one_div (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (V : a.RepStructDep)
    (g : RenamingGroup) (z : ι → ℤ) (s t : Struct4 dep → ℝ≥0) (l : ℤ) (hw : LeOneAnd s t)
    (hoff : Pred48 (permuteDefUpdateEq g a.frame) (G.absEqGt dep z a.frame) K.π) :
    a.Pred46 (NSGlobalSystemDegree.appUnitDef A g ((V.rep s t).step l)) (a.absFalseDepStep z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.Pred46 (NSGlobalSystemDegree.appUnitDef A g ((V.rep s t).step l)) (a.absFalseDepStep 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.andLevel_absEq_dep_frame h hw.1 hoff
  refine ⟨V.pred_appUnit_rep_step h hs l hw hy, fun hle => V.pred_appUnit_rep_step h hs l hw ?_⟩
  exact (LevelDefImp.andLevel_absEq_smul_iff _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((LevelDefImp.andLevel_absEq_smul_iff _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem RepStructDep.pred_moveRep_levelPrimes_one (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (V : a.RepStructDep)
    (x : G.StructImpGeZero dep (ι → ℤ)) (hx : a.PredAndLeOne x) :
    a.Pred46 (V.moveRepStep x) (V.levelPrimesFrameZeroZero x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.Pred46 (V.moveRepStep x) (a.absFalseDepStep x.y x.s x.t (x.β * K.sqrtDefEq)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.field144 x.y hx.1
  refine ⟨(V.pred_appUnit_rep_step_absFalse_one_div h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have h9 := V.mulSqrtDefLe x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sqrtDefEq| ≤
      2 * K.fn171 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h9.1, h9.2]
  have hT := a.pred_step_absFalse_one h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.andLevel_absEq_dep_frame h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.fn171 4) / K.lamDefEq = 4 / (K.Q : ℝ) ^ 4 := by
    rw [LevelDefImp.eq_lamDef_div_pow]
    field_simp [h.zero_lt_lamDef.ne', (h.zero_lt_pow3 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.zero_lt_pow3 4) (h.pow_le_pow2 (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end PrimesFrameDep

end ExplicitBounds2.ZeroZero2

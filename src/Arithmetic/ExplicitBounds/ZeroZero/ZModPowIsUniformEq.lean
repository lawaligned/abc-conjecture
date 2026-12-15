import Arithmetic.ExplicitBounds.ZeroZero.DefEvalMoveRepLeMulInnerIndic
import Arithmetic.ExplicitBounds.ZeroZero.LeStepZeroOfExistsDist
import Arithmetic.ExplicitBounds.ZeroZero.AppUnitInvEq
import Arithmetic.ExplicitBounds.ZeroZero.AndLevelAbsEqSmulIff
import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard
import Arithmetic.ExplicitBounds.ZeroZero.PredMoveRepLevelPrimesOne

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem zero_le_rel_and (A : GlobalSystem) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ ModularVal.rel S T ∧ ModularVal.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (ModularVal.strict.monotone inf_le_left),
    (sub_le_self _ (RFiltration.zero_le28 _)).trans ((RFiltration.le_totalOf2 _).trans_eq (A.pl q).totalOf_eq_one)⟩

private theorem nrm_indic_average_le_one (A : GlobalSystem) (q : Nat.Primes) (T : A.M.Sub Unit) :
    nrm (RFiltration.indic T).average2 ≤ 1 := by
  have hm := (A.pl q).totalOf_eq_one
  have hsq : nrm (RFiltration.indic T) ^ 2 ≤ 1 :=
    (RFiltration.nrm_indic_pow_eq T).trans_le ((RFiltration.le_totalOf2 T).trans_eq hm)
  exact (RFiltration.nrm_average_le hm (RFiltration.indic T)).trans ((sq_le_one_iff₀ (zero_le_nrm _)).1 hsq)

namespace PrimesFrameDep.RepStructDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimesFrameDep K dep τ}
  (V : a.RepStructDep)

private theorem add_mul_add_mul_add_mul_add (h : K.LeZeroLt) :
    4 + 2 * (K.fn171 3 * K.J) + 2 * (K.fn171 10 * K.J) + K.fn171 10 * K.J +
      K.J * (2 * K.fn171 60 + 1 + 2 * K.fn171 10) + 2 * K.fn171 4 * K.J ≤
        K.fn171 2 * K.J := by
  have tendstoAtTop := h.one_le11
  have x4 := h.one_le25 (i := 60) le_rfl
  have h₁ := h.mul_le17 (i := 2) (j := 3) (by norm_num)
  have h₂ := h.mul_le17 (i := 3) (j := 4) (by norm_num)
  have h₃ := h.mul_le17 (i := 4) (j := 10) (by norm_num)
  have h₄ := h.mul_le17 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.fn171 3 + 2 * K.fn171 4 + 5 * K.fn171 10 + 7 * K.fn171 60 ≤
      K.fn171 2 := by
    linarith [h.zero_lt27 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans tendstoAtTop),
    mul_nonneg (sub_nonneg.2 x4) (zero_le_one.trans tendstoAtTop)]

theorem subLog_le_mul (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : Term (G.StructImpGeZero dep (ι → ℤ))) (hz : a.Pred6 z) (e3 : a.ExistsEqZero ω)
    (hω : ∀ l, ω l ≤ 1) (h6 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.AllAtoms a.PredAndLeOne)
    (hx' : x'.AllAtoms a.PredAndLeOne) (hw : numAtoms x + numAtoms x' ≤ K.Q)
    (h8 : ∀ β, x.eval V.moveRepStep ≤ V.moveRepStep ⟨0, 0, Pi.single β 1, 0⟩)
    (x4 : (x.eval V.moveRepStep ⊔ x'.eval V.moveRepStep) ⊓
      V.moveRepStep ⟨0, 0, fun β => ω (G.Struct4.eq38 β), γ⟩ ≤ x'.eval V.moveRepStep) :
    NSGlobalSystemDegree.subLogMulRelInclDef A a.q (x.eval V.moveRepStep) (x'.eval V.moveRepStep) ≤
      γ * K.sqrtDefEq * K.J * ModularVal.rel (x.eval V.moveRepStep) (x'.eval V.moveRepStep) -
        a.def3 z (x.eval V.moveRepStep) - a.def3 0 (x'.eval V.moveRepStep) +
        K.fn171 2 * K.J := by
  obtain ⟨p, x5, x6, x7⟩ := e3
  set S := x.eval V.moveRepStep
  set T := x'.eval V.moveRepStep
  set c : Struct4 dep → ℝ≥0 := fun β => ω (G.Struct4.eq38 β)
  have tendstoAtTop : 0 ≤ K.J := h.zero_lt24.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.le_step_zero_of_exists_dist h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.Struct70 S := (V.struct_eval h hs x hx (le_of_add_le_left hw)).1
  have hT : A.Struct70 T := (V.struct_eval h hs x' hx' (le_of_add_le_right hw)).1
  have h9 : ∀ U, NSGlobalSystemDegree.def3 d a.q a.Λ U + K.J * inner_ (RFiltration.indic U).average2 y.average2 - K.fn171
      10 * K.J ≤
      NSGlobalSystemDegree.def3 d a.q p U := by
    intro U
    have x8 := (x6 _ (hrep.mono h (h.le256 (by norm_num)) (by norm_num)
      (h.one_le_pow4 10))).2 (RFiltration.indic U)
    have hΛ := (NSGlobalSystemDegree.lipschitz2.aux14 A d a.q a.Λ a.fn269).1 U 1
    have hp := (NSGlobalSystemDegree.lipschitz2.aux14 A d a.q p x5).1 U 1
    simp only [NSGlobalSystemDegree.subLogMul, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (nrm_indic_average_le_one A a.q U)
      (mul_nonneg (h.zero_lt27 10).le tendstoAtTop)
    linarith
  have h10 : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      NSGlobalSystemDegree.def3 d a.q p U ≤ K.J * inner_ (RFiltration.indic U).average2 y.average2 + K.fn171 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.def_eval_moveRep_le_mul_inner__indic h hs ω p (x ⊔ x') hω x5 x6 ⟨hx, hx'⟩ hw
    · exact V.def_eval_moveRep_le_mul_inner__indic h hs ω p (x ⊓ x') hω x5 x6 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.fn171 60 + 1 := by
    have x9 := (hrep.smul h (a.move z) a.locAnd.1).andLevel2 h (a.field144 z hz)
    have hframe : K.AndLevelMul a.frame (G.wt dep 0 c) (a.move z • y) (K.fn171 60) 99 1 := by
      have := (LevelDefImp.andLevel_absEq_smul_iff (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.fn171 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have x2 := (LevelDefImp.eqGt_level_zero_and h (Z' := a.frame) 1 a.locAnd (fun α => (a.size α).2)
      (card_depBool_dep_le_pow_and_card h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.mul_pow_le_pow3 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.aux434 h x2 hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h11 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.moveRepStep ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [moveRepStep, a.move_eq]
      exact A.act.one Unit _
    rw [← e]
    exact x4
  have hIB := ExplicitBounds2.ZeroZero2.subLog_le_mul d hS hT x5 tendstoAtTop h11 (hsub _ h8) h10 h9
    (x7 z hz h6)
  obtain ⟨hr0, hr1⟩ := zero_le_rel_and A a.q S T
  have h14 : a.def3 0 T = NSGlobalSystemDegree.def3 d a.q a.Λ T :=
      by simp [def3, a.move_eq]
  have h15 : a.def3 z S = NSGlobalSystemDegree.def3 d a.q (a.move z • a.Λ) S := rfl
  have x10 := (V.mulSqrtDefLe 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * ModularVal.rel S T ≤
      γ * K.sqrtDefEq * K.J * ModularVal.rel S T + 2 * K.fn171 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x10 tendstoAtTop) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.zero_lt27 4).le) tendstoAtTop) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) tendstoAtTop
  rw [h14, h15]
  linarith [add_mul_add_mul_add_mul_add h, hIB]

private theorem existsFinset_map_sum_mul (S : FinsetPrimesMem d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.ExistsFinsetPrimesCardLe (sz x * c) (r x)) →
      S.ExistsFinsetPrimesCardLe ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, x3, -⟩ := oneLe15
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (x3 S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem zMod_pow_isUniform_eq (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (𝒲 : List (Term (G.StructImpGeZero dep (ι → ℤ)))) (M : ℤ) (x3 : ∀ x ∈ 𝒲, x.AllAtoms a.PredAndLeOne)
    (hw : (𝒲.map numAtoms).sum ≤ K.Q) (hM : M ≠ 0) (h6 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.fn268, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : bool dep → Omega → ZMod ((P : ℕ) ^ n), IsUniform (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |ModularVal.val (x.eval V.moveRepStep) -
          ModularVal.val (x.eval fun i => a.absFalseDepStep i.y i.s i.t (i.β * K.sqrtDefEq) P E)| ≤
            numAtoms x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := oneLe15
  have hμ : 0 ≤ K.μ := h.zero_le40
  have h8 : ∀ x ∈ 𝒲, K.level.ExistsFinsetPrimesCardLe (numAtoms x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, IsUniformEqGt ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        ModularVal.spread (A.red P (x.eval V.moveRepStep))
          (x.eval fun i => a.absFalseDepStep i.y i.s i.t (i.β * K.sqrtDefEq) P E) ≤
            numAtoms x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : numAtoms x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h9 := h.mul_pow_le_pow3 (i := 1) (j := 9) (by norm_num)
    have h10 : numAtoms x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9; omega
    have h11 := PrimesFrameDep.Pred46.eval h hs V.moveRepStep
      (fun i => a.absFalseDepStep i.y i.s i.t (i.β * K.sqrtDefEq)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((x3 x hx).mono fun i hi => (V.pred_moveRep_levelPrimes_one h hs i hi).2) h10
    exact hmono K.level _ _ _ _ h11.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have x2 := (LevelDefImp.eqGt_level_zero_and h (Z' := a.frame) 1 a.locAnd (fun α => (a.size α).2)
    (card_depBool_dep_le_pow_and_card h hs).2.2).1
  have e3 : K.level.ExistsFinsetPrimesCardLe 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map numAtoms).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.fn268.card := by
    refine h.lt_card ?_
    have h₁ : ((𝒲.map numAtoms).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.pow_le_pow2 (i := 1) (j := 20) (by norm_num))
        h.zero_lt24.le
      rw [pow_one] at this
      exact this.trans h.pow_mul_le
    have h₃ := h.mul_pow_le_pow2 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.le197]) hμ
    linarith [h.one_le20]
  obtain ⟨P, x4, ⟨⟨x5, h14⟩, x6⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (existsFinset_map_sum_mul K.level numAtoms (4 * K.μ) _ 𝒲 h8)
        (hdvd K.level M (K.Q * K.J) hM h6)) e3) x2) hcard
  refine ⟨P, x4, x6, h14.1, E, hE.1, fun x hx => ?_⟩
  have hd := (x5 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.zeroLtAnd.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.zero_lt_pow3 4) (h.pow_le_pow2 (by norm_num))
  have h15 : ModularVal.val (A.red P (x.eval V.moveRepStep)) = ModularVal.val (x.eval V.moveRepStep) :=
    A.fintypeSubDimOfEq P _
  rw [← h15]
  refine (ModularVal.abs_sub_abs_le3 _ _).trans (hd.trans ?_)
  have h16 : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end PrimesFrameDep.RepStructDep

end ExplicitBounds2.ZeroZero2

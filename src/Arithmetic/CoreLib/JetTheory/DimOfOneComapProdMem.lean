module

public import Arithmetic.CoreLib.JetTheory.ZeroLtProdVar
import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

private theorem le157 {L : Type*} [ValLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (eqGt5 : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ModularVal.le79 (inf_le_inf_left E eqGt5)
  have h₂ := ModularVal.sub_le_sub4 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ModularVal.modular (Y ⊔ V') T
  have h₄ := ValLattice.zero_le28 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ModularVal.le79 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section Sec54
variable {K : Type} [Field K] {M : FinSystem.{0} K}

private theorem dimOf_mapEnd_aeval_sub {g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.oneComapCompLeft (g ^ n) ⊥) : dimOf (A.mapEnd (Polynomial.aeval g f) : M.Sub Unit) = dimOf A := by
  have field42 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := field42.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.oneComapCompLeft (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.mapEnd_one_eq _).ge.trans ?_)
    rw [← one]
    refine (Sub.mapEnd_add_le_mapEnd _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul_eq_mapEnd] <;>
      refine (Sub.mapEnd_le_mapEnd _ ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_le ?_)).trans (Sub.bot_sub_mapEnd_eq _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [dimOf_eq_dimOf_mapEnd_sub_add_dimOf (Polynomial.aeval g f) A, bot, dimOf_bot_sub_eq, add_zero]

private theorem mapEnd_aeval_le {g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.oneComapCompLeft (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) : A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.mapEnd_sum_mem_le fun i _ => (Sub.mapEnd_smul_le_mapEnd _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mapEnd_mul_eq_mapEnd]
    exact ((Sub.mapEnd_le_mapEnd _ ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_le hA)).trans (Sub.bot_sub_mapEnd_eq _).le).trans bot_le
end Sec54

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace Struct47
variable (S : Struct47 dep)

private theorem defVar_lt_add_one : (S.defVarTDep : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.zero_lt20.le

private theorem le159 : 8 ≤ S.P.N := by
  have h₁ := S.le235
  have h₂ := S.ok.one12
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (Jet.VarT dep) * S.P.ε := by positivity
  rw [S.ok.eqMul] at h₁
  nlinarith [S.zero_lt20]

private theorem measurableSet_interAbs_inter_abs (c : ℝ) :
    MeasurableSet (S.P.interAbsZero ∩ {ω | ∀ β' : Jet.VarT dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_def_imp (B := Jet.VarT dep)
  refine S.P.measurableSet_interAbs_set_def.inter ?_
  measurability

private theorem zero_le_and_lt2 {ω : Def2 (Jet.VarT dep)} (h : ω ∈ S.P.interAbsZero) (β : Jet.VarT dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [add2] at h₁
  exact ⟨(h.2 β).1, by simp only [Struct39.y]; linarith⟩

private theorem one_dep_real_interAbs : (fn61 (one11 dep) S.κ).real (S.P.interAbsZero ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.defVarTDep + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (Jet.VarT dep)) := by
  have hN := S.le159
  have x2 := S.defVar_lt_add_one
  let G : Set (Jet.VarT dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.interAbsZero ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.defVarTDep + 2} ⊆ S.P.interAbsEq G := fun ω h =>
    ⟨h.1.1, fun β => (S.zero_le_and_lt2 h.1 β).1, fun β => by linarith [(S.zero_le_and_lt2 h.1 β).2, h.2 β]⟩
  have fn269 : volume.real G = (3 * S.P.N) ^ Fintype.card (Jet.VarT dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.setImpMeasurableSet G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [fn269] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (Jet.VarT dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (Jet.VarT dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.one12, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem dimOf_cell_interAbs_inter (β : Jet.VarT dep) :
    dimOf (S.X.C.cell (S.P.interAbsZero ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.defVarTDep + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.defVarTDep)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.defVarTDep - 2) _ S.P.s (S.measurableSet_interAbs_inter_abs _) S.ok.zeroLe
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [Struct39.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.zero_le_and_lt2 h.1 β
    have field32 := S.ok.field32 β
    simp only [Struct39.y] at h₁
    have hj : (0 : ℝ) < (one11 dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (one11 dep β * (ω β).1 + (ω β).2) / (one11 dep β + 1) + (S.P.A + S.P.Δ) / (one11 dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (one11 dep β)) (h₀.trans h₁.le)]
    linarith [S.defVar_lt_add_one, S.zero_lt20]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.one_dep_real_interAbs (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem aux298 (β : Jet.VarT dep) :
    dimOf (S.m.lift (S.X.C.cell (S.P.interAbsZero ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.defVarTDep + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.defVarTDep))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := by
  have meet := S.dimOf_cell_interAbs_inter β
  set E := S.X.C.cell (S.P.interAbsZero ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.defVarTDep + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.defVarTDep) with hY
  let T : Set (Def2 (Jet.VarT dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurableSet_absLe_set_def3 (B := Jet.VarT dep)
  have hK : S.X.fn272 S.P ≤ S.X.C.cell S.P.absLeAddᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.measurableSetImpMeasurableSetImpCell _ _ hV.compl hT]
    refine S.X.C.le174 (S.P.measurableSet_absLe_set_def2.diff S.P.measurableSet_interAbs_set_def) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.absLeAdd ⊔ Y ⊓ S.X.C.cell S.P.absLeAddᶜ :=
    S.X.field72 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have fn97 : dimOf (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.fn272 S.P)) ≤ dimOf (E ⊓ Y) + val (S.X.C.cell T) :=
    le157 (S.X.C.isCompl_cell hV) keep
      (S.X.C.le174 (S.measurableSet_interAbs_inter_abs _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.measurableSetImpCell T hT, S.X.law] at fn97
  rw [← S.m.liftEqLift2 Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.dimOfLe _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [dimOf_le_dimOf2 (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.fn272 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    zero_le_dimOf (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.fn272 S.P) ⊓ S.X.fn272 S.P)]

private theorem powOne_pow_eq_pow (β : Jet.VarT dep) (i : ℕ) :
    S.powOneDef β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [powOneDef, ← pow_mul, map_pow]

private theorem aux_mapEnd_powOne_pow (β : Jet.VarT dep) (i : ℕ) {H H' : Set (Jet.VarT dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.relDim d' β = S.relDim d β + i → (∀ β' ≠ β, S.relDim d' β' = S.relDim d β') → d' ∈ H') :
    (S.m.a.G.aux36 H).mapEnd (S.powOneDef β ^ i) ≤ S.m.a.G.aux36 H' := by
  have mv := S.monomial_one (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← powOne_pow_eq_pow] at mv
  refine (S.m.a.G.aux_mapEnd_le_aux4 (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.aux_le_aux ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [TransferProp.relDim, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [TransferProp.relDim, Finsupp.single_eq_of_ne hβ]

private theorem aux_abs_relDim_le : S.m.a.G.aux36 {d | ∀ β', S.relDim d β' ≤ 2 * S.defVarTDep} ≤
    S.m.lift (S.X.C.cell (S.P.interAbsZero ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.defVarTDep + 2})) := by
  refine S.m.a.G.le245 fun d hd => (S.m.auxLeLiftCellInterAbs d).trans (S.m.mono (S.X.C.le174 ?_ (S.measurableSet_interAbs_inter_abs _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_def_imp (B := Jet.VarT dep)
    refine S.P.measurableSet_interAbs_set_def.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem aux_abs_relDim_le_defVar_mapEnd_intPt (β : Jet.VarT dep) {J : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (tendstoAtTop : J ∈ Jet.fn256 S.p (Fpbar S.p) (dep := Jet.oneAddOne dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.field71 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.aux36 {d | S.relDim d β ≤ S.defVarTDep}).mapEnd
      (fn219 S.m.a.T (Jet.intPt S.p (Fpbar S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.defVarTDep)) := by
  have eq_mulSub_card_absNe : fn126 {β} = Pi.single β 1 := by
    funext β'
    simp [fn126, Pi.single_apply]
  rw [Sub.mapEnd_mul_eq_mapEnd, ← eq_mulSub_card_absNe]
  refine (Sub.mapEnd_le_mapEnd _ (S.aux_mapEnd_le_aux3 tendstoAtTop _)).trans (S.m.a.G.mapEnd_le4 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.field71 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.field71 + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.relDim (d + w) β = S.relDim d β + (w β : ℝ) / (S.p : ℝ) ^ (S.field71 + β.1.2) := by
    simp only [TransferProp.relDim, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.relDim d β ≤ S.defVarTDep from hd]

theorem dimOf_oneComap_powOne_pow (β : Jet.VarT dep) :
    dimOf (Sub.oneComapCompLeft (S.powOneDef β ^ S.defVarTDep) ⊥ ⊓ S.m.a.G.aux36 {d | S.relDim d β ≤ S.defVarTDep ∧ ∀ β', S.relDim d β' ≤ 2 * S.defVarTDep}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := by
  obtain ⟨J, tendstoAtTop, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.powOneDef β) f := e
  rw [← dimOf_mapEnd_aeval_sub hf inf_le_left]
  refine (dimOf_le_dimOf2 (le_inf ?_ ?_)).trans (S.aux298 β)
  · refine (mapEnd_aeval_le f inf_le_left fun i hi => ?_).trans S.aux_abs_relDim_le
    refine (Sub.mapEnd_le_mapEnd _ inf_le_right).trans (S.aux_mapEnd_powOne_pow β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.mapEnd_le_mapEnd _ (inf_le_right.trans (S.m.a.G.aux_le_aux fun d hd _ => hd.1))).trans (S.aux_abs_relDim_le_defVar_mapEnd_intPt β tendstoAtTop)

private theorem dimOf_oneComap_prod_mem (T : Finset (Jet.VarT dep)) :
    dimOf (Sub.oneComapCompLeft (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.defVarTDep))) ⊥ ⊓
      S.m.a.G.aux36 {d | (∀ β ∈ T, S.relDim d β ≤ S.defVarTDep) ∧ ∀ β, S.relDim d β ≤ 2 * S.defVarTDep}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.oneComapCompLeft (1 : S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.mapEnd_one_eq _).ge.trans ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_u_le _))
    simp [bot, dimOf_bot_sub_eq]
  | insert β T hβ ih =>
    rw [dimOf_eq_dimOf_mapEnd_sub_add_dimOf (S.powOneDef β ^ S.defVarTDep), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← powOne_pow_eq_pow]
    refine add_le_add ((dimOf_le_dimOf2 (le_inf ?_ ?_)).trans ih) ((dimOf_le_dimOf2 (le_inf inf_le_right ?_)).trans (S.dimOf_oneComap_powOne_pow β))
    · refine (Sub.galoisConnection_mapEnd_eq_oneComap _).le_u ?_
      rw [← Sub.mapEnd_mul_eq_mapEnd]
      exact (Sub.galoisConnection_mapEnd_eq_oneComap _).l_le inf_le_left
    · refine (Sub.mapEnd_le_mapEnd _ inf_le_right).trans
        (S.aux_mapEnd_powOne_pow β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.aux_le_aux fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : dimOf (S.botEq ⊓ S.m.a.G.aux36 {d | ∀ β, S.relDim d β ≤ S.defVarTDep}) ≤
    5 * Fintype.card (Jet.VarT dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) := by
  refine le_trans (dimOf_le_dimOf2 (inf_le_inf_left _ (S.m.a.G.aux_le_aux fun d hd _ => ?_)))
    ((S.dimOf_oneComap_prod_mem Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.defVarTDep]⟩
  · rw [Finset.card_univ]
    ring
end Struct47

end CoreLib.JetTheory.TransferProp

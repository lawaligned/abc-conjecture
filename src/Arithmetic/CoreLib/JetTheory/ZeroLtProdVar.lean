module

public import Arithmetic.CoreLib.JetTheory.DefVarTDep
public import Arithmetic.CoreLib.JetTheory.ActOnTheoremStruct
public import Arithmetic.CoreLib.JetTheory.LiftOfExistsSurjLe
public import Arithmetic.CoreLib.JetTheory.ZeroConstantCoeffEq
public import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq
import Arithmetic.CoreLib.JetTheory.Commute
import Arithmetic.CoreLib.JetTheory.CarrierEqAbsMapEndLe

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_algFpbar {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (Fpbar p) A] {T : Jet.Mon (Jet.oneAddOne dep) →₀ A} {D : ℕ}
    (h : Jet.ZeroEqOneAddWittPt p (Fpbar p) T) (h8 : ∀ I (β : Jet.VarT dep), p ^ (D + β.1.2 + 1) ≤ Jet.pdeg p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (AlgFpbarDep p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := Jet.lift_of_exists_surjLe p dep (Fpbar p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h h8
  obtain ⟨μ, hμ⟩ := NSAbcNull.eq_of_exists_mvPolynomial (K := Fpbar p) ν fun β β' => NSAbcNull.commute3 h (hν.mem6 β) (hν.mem6 β')
  obtain ⟨b, hb⟩ := NSAbcNull.eq299 (π N) {a | Jet.weightEqGt p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem Struct19.zero3 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}
    {X : Struct20 p Ω j κ} {P : Struct39} {D : ℕ} (m : Struct19 X P D) (h : P.R + P.Δ + 3 ≤ p) (I : Jet.Mon (oneAddOne j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ Jet.pdeg p I β) : m.a.T I = 0 := by
  refine NSAbcNull.eq_zero66 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + Jet.pdeg p I) = 0 := by
    by_contra h6
    have top := m.top _ h6 β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + Jet.pdeg p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [relDim, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.mulEqAddPdegMul, zero, zero_mul]

namespace Struct47
variable (S : Struct47 dep)
abbrev relDim (d : Jet.VarT dep → ℕ) (β : Jet.VarT dep) : ℝ := TransferProp.relDim S.p (one11 dep) S.field71 d β

private theorem one12 : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (Jet.VarT dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.one12]
private theorem zero_lt8 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.le24]) S.ok.ε_pos.le
private theorem zero_lt13 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem zero_lt20 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.eqMul, S.zero_lt8]) S.ok.ε_pos.le
theorem le235 : 8 ≤ S.P.Δ := by nlinarith [S.ok.le24, S.one12, S.zero_lt8]
theorem le233 : S.P.N ≤ S.p := by linarith [S.ok.mulLe2, S.cut, S.zero_lt8, S.zero_lt20]
theorem zero_lt_prodVar : 0 < S.prodVarTDepPowOne := Finset.prod_pos fun _ _ => pow_pos S.zero_lt13 _

theorem le_alg : S.X.fn272 S.P ≤ S.X.Alg S.P := by
  refine S.X.C.le174 (S.P.measurableSet_absLe_set_def2.diff S.P.measurableSet_interAbs_set_def) S.P.measurableSet_absLe_set_def
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.mulLe2, S.zero_lt20]
theorem alg_le : S.X.Alg S.P ≤ S.X.M S.P :=
  S.X.C.le174 S.P.measurableSet_absLe_set_def S.P.measurableSet_absLe_set_def2 Set.inter_subset_left.eventuallyLE
private theorem absLe_eq_interAbs_absZero : S.P.absLeAddAndZero \ S.P.absLeInterAbs = S.P.interAbsEq (absZeroZeroSection (Jet.VarT dep) S.P.N) := by
  ext ω
  simp only [Struct39.absLeInterAbs, Struct39.absLeAddAndZero, Struct39.interAbsEq, Struct39.absLeAdd, absZeroZeroSection, absZeroLeAndSum, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have x2 := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => x2 (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => x2 (.inr h)⟩
  · rintro ⟨fn94, hx, hN⟩
    refine ⟨fun β => ⟨(fn94 β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (fn94 β).2.not_ge h
    · exact hN.not_ge h
theorem relAlg_eq_one_dep : S.X.relAlgDef S.P = (fn61 (one11 dep) S.κ).real (S.P.interAbsEq (absZeroZeroSection (Jet.VarT dep) S.P.N)) := by
  rw [← S.absLe_eq_interAbs_absZero, measureReal_sdiff (s₂ := S.P.absLeInterAbs) Set.inter_subset_left S.P.measurableSet_absLe_set_def, Struct20.relAlgDef, ModularVal.rel,
    inf_eq_right.2 S.alg_le, Struct20.M, Struct20.Alg, S.X.C.measurableSetImpCell _ S.P.measurableSet_absLe_set_def2,
    S.X.C.measurableSetImpCell _ S.P.measurableSet_absLe_set_def, S.X.law]
theorem abs_relAlg_sub_mul : |S.X.relAlgDef S.P - S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N)| ≤
    10 * Fintype.card (Jet.VarT dep) * S.P.ε * (S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N)) := by
  rw [S.relAlg_eq_one_dep]
  refine S.ok.setImpMeasurableSet _ (measurableSet_absZero _ _ _) fun x hx β => ⟨(zero_le_and_le _ _ _ x hx β).1, ?_⟩
  linarith [(zero_le_and_le _ _ _ x hx β).2, S.zero_lt20]
private theorem mul_real_absZero_varT_dep_le_mul : S.P.r * volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N) ≤ 2 * S.X.relAlgDef S.P := by
  have h := (abs_le.1 S.abs_relAlg_sub_mul).1
  have fn94 := (mul_pos S.ok.r_pos (zero_lt_real_absZero (B := Jet.VarT dep) S.zero_lt20)).le
  have hε : 10 * Fintype.card (Jet.VarT dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.one12, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε fn94]
theorem zero_lt_relAlg : 0 < S.X.relAlgDef S.P := by
  linarith [S.mul_real_absZero_varT_dep_le_mul, mul_pos S.ok.r_pos (zero_lt_real_absZero (B := Jet.VarT dep) S.zero_lt20)]
theorem mul_pow_card_varT : S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep) ≤ 2 * S.X.relAlgDef S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (div_card_pow_card S.zero_lt20)) S.ok.r_pos.le).trans S.mul_real_absZero_varT_dep_le_mul
  rcases Nat.eq_zero_or_pos (Fintype.card (Jet.VarT dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.zero_lt8.le ?_ _
    have hε : S.P.ε * Fintype.card (Jet.VarT dep) ≤ 1 := by nlinarith [S.ok.one12, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.eqMul]
    nlinarith [S.zero_lt20]

theorem mem_def_iff_div {t d : Jet.VarT dep → ℕ} : d ∈ S.def6 t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.relDim d β ∧ S.relDim d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.field71 := pow_pos S.zero_lt13 _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.zero_lt13 _
  have e : S.relDim d β = d β / S.p ^ S.field71 / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem add_pow_field_smul {t d : Jet.VarT dep → ℕ} (s : Jet.VarT dep → ℕ) : d + S.p ^ S.field71 • s ∈ S.def6 (t + s) ↔ d ∈ S.def6 t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem eq306 {t t' d : Jet.VarT dep → ℕ} (h : d ∈ S.def6 t) (h' : d ∈ S.def6 t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem aux_abs_add_card : S.m.a.G.aux36 {d | S.P.N + Fintype.card (Jet.VarT dep) * (S.P.Δ + 2) ≤ ∑ β, S.relDim d β} ≤
    S.m.lift (S.X.Alg S.P) := by
  refine S.m.a.G.le245 fun d hd => (S.m.auxLeLiftCellInterAbs d).trans (S.m.mono ?_)
  have field91 : MeasurableSet {ω : Def2 (Jet.VarT dep) | ∀ β, |S.P.y ω β - S.relDim d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_def_imp).sub_const _).abs) measurable_const
  refine S.X.C.le174 (S.P.measurableSet_interAbs_set_def.inter field91) S.P.measurableSet_absLe_set_def (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨fn94, hx⟩, hy⟩
  refine ⟨fun β => ⟨(fn94 β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.relDim d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (fn94 β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.relDim d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem lift_alg_le_aux : S.m.lift (S.X.Alg S.P) ≤ S.m.a.G.aux36 {d | S.P.N - 2 * Fintype.card (Jet.VarT dep) ≤ ∑ β, S.relDim d β} := by
  refine (S.m.field108 _ S.P.measurableSet_absLe_set_def).trans (S.m.a.G.aux_le_aux ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, fn94, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (fn94 β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.relDim d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (fn94 β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.relDim d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem Eq10.mul {s s' : Jet.VarT dep → ℕ} {f g} (h : S.Eq10 s f) (h' : S.Eq10 s' g) : S.Eq10 (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem Eq10.fn237 {s : Jet.VarT dep → ℕ} {f} (h : S.Eq10 s f) (t : Jet.VarT dep → ℕ) :
    (S.fn237 t).mapEnd f ≤ S.fn237 (t + s) :=
  NSAbcNull.aux_mapEnd_le_aux _ h fun _ hd => (S.add_pow_field_smul s).2 hd
theorem aux317 {s : Jet.Mon dep} {f} (h : f ∈ Jet.eqGtEqPowMul S.p (Fpbar S.p) S.field71 S.m.a.T s) : S.Eq10 s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show Jet.pdeg S.p I = S.p ^ S.field71 • (s : Jet.VarT dep → ℕ) from funext hI]
    exact S.m.a.mulEqAddPdegMul I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem zero_one : S.Eq10 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem Eq10.pow {s : Jet.VarT dep → ℕ} {f} (h : S.Eq10 s f) (n : ℕ) : S.Eq10 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact zero_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem Eq10.prOf_def_add_mul_prOf_def_eq {s a : Jet.VarT dep → ℕ} {f} (h : S.Eq10 s f) (h6 : s ≠ a) (t : Jet.VarT dep → ℕ) :
    S.m.a.G.prOf (S.def6 (t + a)) * f * S.m.a.G.prOf (S.def6 t) = 0 :=
  NSAbcNull.prOf_mul_prOf_eq _ h fun _ hd hd' =>
    h6 (add_left_cancel (S.eq306 ((S.add_pow_field_smul s).2 hd) hd'))
variable (S)
theorem monomial_one (a : Jet.Mon dep) : S.Eq10 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ zero_one
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((aux317 (S.h.lift.mem6 β)).pow n)
theorem aux_mapEnd_le_aux3 {Q : (Jet.VarT dep → ℕ) → Prop} {f} (h : f ∈ Jet.fn256 S.p (Fpbar S.p) (dep := Jet.oneAddOne dep) S.m.a.T Q)
    (H : Set (Jet.VarT dep → ℕ)) :
    (S.m.a.G.aux36 H).mapEnd f ≤ S.m.a.G.aux36 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := NSAbcNull.carrierEqAbsMapEndLe _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact NSAbcNull.aux_mapEnd_le_aux _ (S.m.a.mulEqAddPdegMul I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : Jet.Mon dep) {U : Submodule (Fpbar S.p) S.m.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (hU : ∀ s : Jet.Mon dep, (∀ ω, Jet.weightEqGt S.p ω s = Jet.weightEqGt S.p ω a) → Jet.affineHeight2 S.p a < Jet.affineHeight2 S.p s →
      ∀ f, S.Eq10 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← NSAbcNull.monomial_one_eq_map] at h
  refine (iSup₂_le fun s hs f hf => hU s (NSAbcNull.weightEq_eq_weightEq hs.1) hs.2 f (aux317 hf) : _ ≤ U) h

theorem mapEnd_monomial_one_le_aux_abs_exists (a : Jet.Mon dep) (t : Jet.VarT dep → ℕ) : (S.fn237 t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.aux36 {d | ∃ s : Jet.Mon dep, (∀ ω, Jet.weightEqGt S.p ω s = Jet.weightEqGt S.p ω a) ∧ d ∈ S.def6 (t + s)} := by
  have one : ∀ s : Jet.Mon dep, (∀ ω, Jet.weightEqGt S.p ω s = Jet.weightEqGt S.p ω a) → ∀ f, S.Eq10 s f → f ∈ NSAbcNull.carrierEqAbsMapEndLe (S.fn237 t)
      (S.m.a.G.aux36 {d | ∃ s : Jet.Mon dep, (∀ ω, Jet.weightEqGt S.p ω s = Jet.weightEqGt S.p ω a) ∧ d ∈ S.def6 (t + s)}) :=
    fun s hs f hf => (hf.fn237 t).trans (S.m.a.G.aux_le_aux fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.monomial_one a))).1 (S.lead a fun s hs _ => one s hs)
theorem prOf_def_add_mul_monomial_one_mul (a : Jet.Mon dep) (t : Jet.VarT dep → ℕ) :
    S.m.a.G.prOf (S.def6 (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.prOf (S.def6 t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.prOf (S.def6 t) := by
  have h := S.lead a (U := NSAbcNull.abcNull (S.m.a.G.prOf (S.def6 (t + a))) (S.m.a.G.prOf (S.def6 t)))
    fun s _ hs f hf => hf.prOf_def_add_mul_prOf_def_eq (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [NSAbcNull.mem_abcNull_iff_mul, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (NSAbcNull.prOf_mul_prOf_eq_mul_prOf _ (S.monomial_one a) fun _ hd => (S.add_pow_field_smul a).2 hd)
theorem prOf_def_add_mul {a a' : Jet.Mon dep} (h6 : a' ≠ a) (h : Jet.affineHeight2 S.p a ≤ Jet.affineHeight2 S.p a') (t : Jet.VarT dep → ℕ) :
    S.m.a.G.prOf (S.def6 (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.prOf (S.def6 t) = 0 := by
  have one : ∀ s : Jet.Mon dep, s ≠ a → ∀ f, S.Eq10 s f →
      f ∈ NSAbcNull.abcNull (S.m.a.G.prOf (S.def6 (t + a))) (S.m.a.G.prOf (S.def6 t)) :=
    fun s hs f hf => hf.prOf_def_add_mul_prOf_def_eq (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' h6 _ (S.monomial_one a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : Jet.Mon dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.defVarTDep
private theorem botEq_eq_bot : S.botEq = Sub.oneComapCompLeft (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem oneComap_monomial_one_bot {a : Jet.Mon dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.defVarTDep) :
    Sub.oneComapCompLeft (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.botEq := by
  have e : (MvPolynomial.monomial S.top 1 : Jet.Alg (Fpbar S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.botEq_eq_bot, e, map_mul, ← (Sub.galoisConnection_mapEnd_eq_oneComap _).le_iff_le, Sub.mapEnd_mul_eq_mapEnd,
    le_bot_iff.1 ((Sub.galoisConnection_mapEnd_eq_oneComap _).l_u_le ⊥), Sub.bot_sub_mapEnd_eq]
theorem pred63 : S.m.a.G.Pred3 S.botEq := S.botEq_eq_bot ▸ S.m.a.G.pred63 (S.monomial_one S.top)
end Struct47

end CoreLib.JetTheory.TransferProp

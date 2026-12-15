import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.LiftOfExistsSurjLe
import Arithmetic.CoreLib.JetTheory.Commute
import Arithmetic.CoreLib.JetTheory.CarrierEqAbsMapEndLe

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp (Fpbar Def2 fn126 Eq6 ImpMonImp Struct20 Struct39 fn219 one11)
open CoreLib.JetTheory.TransferProp.NSAbcNull (prOf_empty_eq_zero prOf_mul_prOf_eq_mul_prOf prOf_mul_prOf_eq
  eq_zero66 aux_mapEnd_le_aux carrierEqAbsMapEndLe commute3 weightEq_eq_weightEq)
open CoreLib.JetTheory.Jet (Mon VarT Alg intPt weightEqGt affineHeight2 indWt Lift fn256 eqGtEqPowMul pdeg val)

section Sec113
variable {K : Type} [Field K] {N : FinSystem.{0} K} {B : Type}

private def divPowTheorem (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem divPow_add_pow_smul {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    divPowTheorem p D (d + p ^ D • s) = divPowTheorem p D d + s :=
  funext fun β => by
    simp only [divPowTheorem, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem mapDomain_divPow_sum_eq (p : ℕ) (G : Eq6 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (divPowTheorem p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.prOf (divPowTheorem p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem sum_eq_gt_mem {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem mapDomain_divPow_eq_prOf (p : ℕ) (G : Eq6 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (divPowTheorem p D) G.π t = G.prOf (divPowTheorem p D ⁻¹' {t}) := by
  rw [← mapDomain_divPow_sum_eq]
  classical
  convert (sum_eq_gt_mem _ t).symm

private def eqMapDomainDivPow (p : ℕ) (G : Eq6 N (B → ℕ)) (D : ℕ) : Eq6 N (B → ℕ) where
  π := Finsupp.mapDomain (divPowTheorem p D) G.π
  idem t := by rw [mapDomain_divPow_eq_prOf, G.prOf_mul_prOf_eq_prOf_inter, Set.inter_self]
  neImpImp t t' h := by
    rw [mapDomain_divPow_eq_prOf, mapDomain_divPow_eq_prOf, G.prOf_mul_prOf_eq_prOf_inter, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      prOf_empty_eq_zero]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem eqMap_eq_prOf_divPow (p : ℕ) (G : Eq6 N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (eqMapDomainDivPow p G D).π t = G.prOf (divPowTheorem p D ⁻¹' {t}) :=
  mapDomain_divPow_eq_prOf p G D t

private theorem eqMap_aux_eq_aux (p : ℕ) (G : Eq6 N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (eqMapDomainDivPow p G D).aux36 H = G.aux36 (divPowTheorem p D ⁻¹' H) := by
  change Sub.mapEnd ((eqMapDomainDivPow p G D).prOf H) ⊤ = Sub.mapEnd (G.prOf _) ⊤
  rw [← mapDomain_divPow_sum_eq]
  rfl

private theorem mapEnd_prOf_le2 {ι : Type} {G : Eq6 N ι} {S : N.Sub Unit} (h : G.Pred3 S)
    (s : Set ι) : S.mapEnd (G.prOf s) ≤ S := by
  classical
  unfold Eq6.prOf Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le_mapEnd f g S).trans (sup_le hf hg))
    ((Sub.mapEnd_zero_eq_bot S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.mapEnd_zero_eq_bot S).trans_le bot_le

private theorem eqMap_pred {p D : ℕ} {G : Eq6 N (B → ℕ)} {S : N.Sub Unit} (h : G.Pred3 S) :
    (eqMapDomainDivPow p G D).Pred3 S :=
  fun t => by rw [eqMap_eq_prOf_divPow]; exact mapEnd_prOf_le2 h _

private theorem mul_eqMap_eq_eqMap {p : ℕ} (hp : 0 < p) {G : Eq6 N (B → ℕ)} {D : ℕ} {f : N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (eqMapDomainDivPow p G D).π t = (eqMapDomainDivPow p G D).π (t + s) * f := by
  rw [eqMap_eq_prOf_divPow, eqMap_eq_prOf_divPow]
  set A := divPowTheorem p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ divPowTheorem p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, divPow_add_pow_smul hp]
    exact add_left_inj s
  have split : G.prOf A + G.prOf Aᶜ = 1 := by
    rw [← G.prOf_union_eq_prOf disjoint_compl_right, Set.union_compl_self, G.prOf_univ_eq_one]
  calc f * G.prOf A = G.prOf (divPowTheorem p D ⁻¹' {t + s}) * f * G.prOf A :=
        (prOf_mul_prOf_eq_mul_prOf G h fun d hd => (mem d).2 hd).symm
    _ = G.prOf (divPowTheorem p D ⁻¹' {t + s}) * f * (G.prOf A + G.prOf Aᶜ) := by
        rw [mul_add, prOf_mul_prOf_eq (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end Sec113

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem divPow_le_relDim_one (D : ℕ) (d : VarT dep → ℕ) (β : VarT dep) :
    divPowOne p (divPowTheorem p D d) β ≤ JetTheory.TransferProp.relDim p (one11 dep) D d β ∧
      JetTheory.TransferProp.relDim p (one11 dep) D d β ≤ divPowOne p (divPowTheorem p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have h8 : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : JetTheory.TransferProp.relDim p (one11 dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [JetTheory.TransferProp.relDim, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one h8).2 hk
  simp only [divPowOne, divPowTheorem]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo h8.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi h8.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem aux209 {D : ℕ} {d : VarT dep → ℕ} {β : VarT dep} {y r : ℝ}
    (h : |y - JetTheory.TransferProp.relDim p (one11 dep) D d β| ≤ r) :
    |y - divPowOne p (divPowTheorem p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := divPow_le_relDim_one (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem relDim_one_dep_add {D : ℕ} {d w : VarT dep → ℕ} {β : VarT dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    JetTheory.TransferProp.relDim p (one11 dep) D (d + w) β ≤
      JetTheory.TransferProp.relDim p (one11 dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : JetTheory.TransferProp.relDim p (one11 dep) D (d + w) β =
      JetTheory.TransferProp.relDim p (one11 dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [JetTheory.TransferProp.relDim, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurableSet_def_abs_sub (P : Struct39) (a : VarT dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : Def2 (VarT dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_def_imp).sub_const _).abs) measurable_const

variable {N : FinSystem.{0} (Fpbar p)}

omit [Finite ι] in
private theorem fpbar_le_fpbar {E : Type} [Ring E] [Algebra (Fpbar p) E] {C : VarT dep → ℕ}
    {t : Mon C →₀ E} {Q Q' : (VarT dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    fn256 p (Fpbar p) t Q ≤ fn256 p (Fpbar p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem mul_eq_add_pow (a : ImpMonImp N (one11 dep)) {D : ℕ} {s : Mon dep} {f : N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (h : f ∈ eqGtEqPowMul p (Fpbar p) D a.T s) (d : VarT dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show pdeg p I = p ^ D • (s : VarT dep → ℕ) from funext hI]
    exact a.mulEqAddPdegMul I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem aux_mapEnd_le_aux_abs_exists_mem (a : ImpMonImp N (one11 dep)) {Q : (VarT dep → ℕ) → Prop}
    {f : N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : f ∈ fn256 p (Fpbar p) a.T Q) (H : Set (VarT dep → ℕ)) :
    (a.G.aux36 H).mapEnd f ≤ a.G.aux36 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := carrierEqAbsMapEndLe _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact aux_mapEnd_le_aux _ (a.mulEqAddPdegMul I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem eq_zero61 (a : ImpMonImp N (one11 dep)) {Q : (VarT dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : f ∈ fn256 p (Fpbar p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (Fpbar p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (Fpbar p)).2
    (eq_zero66 a.G fun d => by rw [a.mulEqAddPdegMul, hQ d _ hI, zero_mul])

variable {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ} {X : Struct20 p Ω (one11 dep) κ} {P : Struct39} {D : ℕ} {η : ℝ}

private theorem eq_zero46 (g : FinSystemZeroFpbarLiftSubRelDim X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : Mon (CoreLib.JetTheory.TransferProp.oneAddOne (one11 dep))) (β : VarT dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ pdeg p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine eq_zero66 g.a.G fun d => ?_
  have zero : g.a.G.π (d + pdeg p I) = 0 := by
    by_contra h6
    have top := g.L.top _ h6 β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + pdeg p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [JetTheory.TransferProp.relDim, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.mulEqAddPdegMul, zero, zero_mul]

private theorem eq_zero96 (g : FinSystemZeroFpbarLiftSubRelDim X P D η)
    (hp : Fintype.card (VarT dep) * (P.R + P.Δ + 2) < p) {f : g.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (h : f ∈ fn256 p (Fpbar p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine eq_zero61 g.a (fun d w hw => ?_) h
  by_contra h6
  have up : ∑ β, JetTheory.TransferProp.relDim p (one11 dep) D (d + w) β ≤
      Fintype.card (VarT dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, JetTheory.TransferProp.relDim p (one11 dep) D (d + w) β ≤ ∑ _β : VarT dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ h6 β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, JetTheory.TransferProp.relDim p (one11 dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def liftEqLift (g : FinSystemZeroFpbarLiftSubRelDim X P D η) :
    LiftSubUnit X P η (eqMapDomainDivPow p g.a.G D) (divPowOne p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  liftEqLift2 := g.L.liftEqLift2
  length := g.L.length
  field17 S h := eqMap_pred (g.L.field17 S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(divPow_le_relDim_one (p := p) D d β).1]
  le_lift t := by
    rw [eqMap_aux_eq_aux]
    refine g.a.G.le245 fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.le174
      (P.measurableSet_interAbs_set_def.inter (measurableSet_def_abs_sub P _ _))
      (P.measurableSet_interAbs_set_def.inter (measurableSet_def_abs_sub P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : divPowTheorem p D d = t := hd
    rw [← e]
    linarith [aux209 (p := p) (hy β)]
  lift_le E hE := by
    rw [eqMap_aux_eq_aux]
    refine (g.L.lift_le E hE).trans (g.a.G.aux_le_aux fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [aux209 (p := p) (hy β)]

private theorem eqMap_aux_mapEnd_intPt (g : FinSystemZeroFpbarLiftSubRelDim X P D η) (z : VarT dep → ℤ) (T : Finset (VarT dep))
    {J : g.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (tendstoAtTop : J ∈ fn256 p (Fpbar p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : VarT dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - divPowOne p t β)) :
    ((eqMapDomainDivPow p g.a.G D).aux36 {t}).mapEnd (fn219 g.a.T (intPt p (Fpbar p) z) * J) ≤
      g.L.lift (X.Y z (fn126 T) 0 c) := by
  rw [eqMap_aux_eq_aux, Sub.mapEnd_mul_eq_mapEnd]
  refine ((Sub.galoisConnection_mapEnd_eq_oneComap _).monotone_l (aux_mapEnd_le_aux_abs_exists_mem g.a tendstoAtTop _)).trans
    (g.a.G.mapEnd_le4 fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : divPowTheorem p D d = t := hd
  have h₁ := relDim_one_dep_add (p := p) (d := d) (hw β hβ)
  have h₂ := (divPow_le_relDim_one (p := p) D d β).2
  rw [← e]
  linarith

private theorem weight_eq_sum_mul {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem mem_support_one_eq {β : VarT dep} {s : Mon dep}
    (h8 : ∀ l, weightEqGt p (indWt {l}) s = weightEqGt p (indWt {l}) (Finsupp.single β 1))
    (h9 : affineHeight2 p (Finsupp.single β 1) < affineHeight2 p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weightEqGt p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : VarT dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ indWt {l} l' := fun l l' => by
    simp only [indWt]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (indWt {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      indWt {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := h8 l
    rwa [weightEqGt, weightEqGt, single, weight_eq_sum_mul] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [affineHeight2, affineHeight2, single, weight_eq_sum_mul] at h9
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have tower2 : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra h6
    have h := deg γ.1.1
    have zero : indWt {γ.1.1} β.1.1 = 0 := by simp [indWt, Ne.symm h6]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (indWt {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (indWt {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [indWt, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨tower2 γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : VarT dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (indWt {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : indWt {β.1.1} γ'.1.1 = 1 := by simp [indWt, tower2 γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : indWt {β.1.1} β.1.1 = 1 := by simp [indWt]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have le24 : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have h10 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, h10, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [weightEq_eq_weightEq h8 1, weightEqGt, single]
    simp

omit [Finite ι] in
private theorem eq_add_sum_eq [Fintype ι] {E : Type} [Ring E] [Algebra (Fpbar p) E]
    {T : Mon (CoreLib.JetTheory.Jet.oneAddOne dep) →₀ E} {e : (ι → ℤ) → Alg (Fpbar p) dep}
    {ϱ : Alg (Fpbar p) dep →ₐ[Fpbar p] E} {ν : VarT dep → E} (hl : Lift p (Fpbar p) D T e ϱ ν) (β : VarT dep) :
    ∃ r : Mon dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ eqGtEqPowMul p (Fpbar p) D T s ∧ (s ∈ r.support →
        (∀ l, weightEqGt p (indWt {l}) s = weightEqGt p (indWt {l}) (Finsupp.single β 1)) ∧
          affineHeight2 p (Finsupp.single β 1) < affineHeight2 p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : Mon dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' h6 _ => by simp [Ne.symm h6],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra h6
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (Fpbar p)).1 (SetLike.le_def.1 (iSup_le fun h => (h6 h).elim) (hr s)))

omit [Finite ι] in
private theorem eq_single_one3 (β : VarT dep) : fn126 {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [fn126, h]

end Action

theorem factPrime103 : FactPrimeFintype11 := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := CoreLib.JetTheory.Jet.lift_of_exists_surjLe p dep (Fpbar p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : VarT dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (VarT dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' D g.a.T g.a.rep fun I β hI =>
    eq_zero46 g (cut β) I β hI
  choose r hr using eq_add_sum_eq hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := eqMapDomainDivPow p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            eq71 := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact mul_eqMap_eq_eqMap hp0 (mul_eq_add_pow g.a (hlift.mem6 β)) t
            mulEqAdd := fun β s t => mul_eqMap_eq_eqMap hp0 (mul_eq_add_pow g.a ((hr β).2 s).1) t
            memSupport := fun β s hs => mem_support_one_eq (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commute3 g.a.rep (hlift.mem6 β) (hlift.mem6 β'),
                commute3 g.a.rep (hlift.mem6 β) ((hr β').2 s').1,
                commute3 g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := liftEqLift g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, tendstoAtTop, x2⟩ := hlift.point z
    rw [sub_eq_zero.1 (eq_zero96 g hp x2)]
    exact eqMap_aux_mapEnd_intPt g _ T (fpbar_le_fpbar (fun w hw β _ => hw β) tendstoAtTop) t c hc
  · obtain ⟨J, tendstoAtTop, f, x3, hf⟩ := hlift.top β
    refine ⟨f, x3, fun t c hc => ?_⟩
    rw [← hf, ← eq_single_one3 β]
    refine eqMap_aux_mapEnd_intPt g _ {β} (fpbar_le_fpbar (fun w hw β' hβ' => ?_) tendstoAtTop) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end Arithmetic2.Assembly

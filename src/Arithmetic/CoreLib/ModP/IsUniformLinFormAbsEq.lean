module

public import Arithmetic.CoreLib.ModP.PredFinOption
public import Arithmetic.CoreLib.ModP.InPolarBoxInPolar

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

namespace NSExistsSetZero
def pointOf (G : OmegaImpZMod W j) (c : Prop) [Decidable c] : OmegaImpZMod W (j + 1) := fun L => if c then ofRVPDigitZero G L else G.up (j + 1) L
theorem bigSum_eq_bigSum_range_eq_gt_pointOf (G : OmegaImpZMod W j) (g : fn85 p j) (s : Finset ℕ) (d : ℕ) :
    bigSumRangeEqGtMem G g s d = bigSum (Finset.range d) fun l => pointOf G (l ∈ s) (linFormEvensAbbrev (absEqGt g l)) := rfl
theorem pointOf_eq_ofRVP (G : OmegaImpZMod W j) {c : Prop} [Decidable c] (hc : c) : pointOf G c = ofRVPDigitZero G := funext fun _ => ite_eq_left hc
theorem pointOf_eq_add_one (G : OmegaImpZMod W j) {c : Prop} [Decidable c] (hc : ¬c) : pointOf G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem isUniform_linForm_absEq2 (g : fn85 p j) (l : ℕ) : IsUniform (linFormEvensAbbrev (absEqGt g l)) := isUniform_linForm2 (mapRange_absEq_ne_zero g l)
theorem absEq_absEq (g : fn85 p j) (s : Finset ℕ) : LocAndPrOf fun i : s => linFormEvensAbbrev (absEqGt g i) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm_absEq g (Function.Embedding.subtype (· ∈ s)))).2
theorem locAnd_univ_finset_eq {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → Omega → Γ}
    (hE : IsUniform fun ω α => E α ω) : LocAndPrOf fun i : (Finset.univ : Finset σ) => E i :=
  (isUniform_eq_gt_iff.1 (hE.comp (cardDiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem isUniform_eq_gt5 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → Omega → Γ}
    (hE : IsUniform fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : IsUniform (paired (E a) (E b)) :=
  hE.comp (cardDiv2 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem isUniform_eq_gt_update_eq_gt_eq {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → Omega → Γ}
    (hE : IsUniform fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    IsUniform fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (cardDiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem linForm_sum_eq_eq {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    linForm q ι (∑ β, c β • a β) = mulSum c fun β => linForm q ι (a β) := by
  classical
  funext ω
  rw [mulSum]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [linForm]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt, ← ih]
theorem eq_gt_mulSum_updateRow {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → Omega → R)
    (a : σ) (r : σ → R) :
    (fun α => mulSum (M.updateRow a r α) E) = Function.update (fun α => mulSum (M α) E) a (mulSum r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : Omega → ZMod (p ^ (j + 1))}
include h hG
theorem eqvIs_pointOf : EqvIsUniformImp (pointOf G c) := by
  by_cases hc : c
  exacts [pointOf_eq_ofRVP G hc ▸ hG.eqvIs h, pointOf_eq_add_one G hc ▸ (hG.bigSum_eq_gt_lt h j.le_succ).1]
theorem pointOf_eq_gt_mul (β : (ZMod (p ^ (j + 1)))ˣ) (hL : IsUniform L) : pointOf G c (fun ω => β * L ω) = pointOf G c L := by
  by_cases hc : c
  exacts [pointOf_eq_ofRVP G hc ▸ hG.ofRVP_eq_gt_mul h β hL, pointOf_eq_add_one G hc ▸ (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.1 β L hL]
theorem pointOf2 (hc : c → c') : Le (pointOf G c) (pointOf G c') := by
  by_cases h₁ : c
  · rw [pointOf_eq_ofRVP G h₁, pointOf_eq_ofRVP G (hc h₁)]
    exact hG.field96 h
  by_cases h₂ : c'
  · rw [pointOf_eq_add_one G h₁, pointOf_eq_ofRVP G h₂]
    exact hG.addOneOfRVP
  · rw [pointOf_eq_add_one G h₁, pointOf_eq_add_one G h₂]
    exact (hG.bigSum_eq_gt_lt h j.le_succ).2.1
theorem pointOf_ofRV : Le (pointOf G c) (ofRV W) := by
  by_cases hc : c
  exacts [pointOf_eq_ofRVP G hc ▸ hG.ofRV2 h, pointOf_eq_add_one G hc ▸ (hG.bigSum_eq_gt_lt h j.le_succ).2.2.1]
theorem pointOf_eq_gt_add (hL : IsUniform (paired L L')) :
    pointOf G c (fun ω => L ω + p * L' ω) ⊞₂ pointOf G c' L' = pointOf G c L ⊞₂ pointOf G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (pointOf2 h hG hc).smul_mul2 (eqvIs_pointOf h hG).eqv (eqvIs_pointOf h hG).eqv p hL
  · rw [pointOf_eq_ofRVP G (Classical.not_imp.1 hc).1, pointOf_eq_add_one G (Classical.not_imp.1 hc).2]
    exact hG.eq77 h hL
theorem inPolar_pointOf_and_dependsOnRV (hL : IsUniform L) : InPolar (pointOf G c L) ∧ DependsOnRV L (pointOf G c L) := ⟨(eqvIs_pointOf h hG).inPolar L hL, (eqvIs_pointOf h hG).eqv.dependsOnRV hL⟩

theorem isUniform_eq_gt_and {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → Omega → ZMod (p ^ (j + 1))}
    (hE : IsUniform fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : pointOf G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ pointOf G (b ∈ s) (E b) = pointOf G (a ∈ s) (E a) ⊞₂ pointOf G (b ∈ s) (E b))
    {E' : σ → Omega → ZMod (p ^ (j + 1))} (h6 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    IsUniform (fun ω α => E' α ω) ∧
      bigSum Finset.univ (fun α => pointOf G (α ∈ s) (E' α)) = bigSum Finset.univ fun α => pointOf G (α ∈ s) (E α) := by
  have u : IsUniform fun ω α => E' α ω :=
    h6 ▸ isUniform_eq_gt_update_eq_gt_eq hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → Omega → ZMod (p ^ (j + 1))}, IsUniform (fun ω α => E α ω) →
      ExistsSetZeroMem Finset.univ fun α => pointOf G (α ∈ s) (E α) := fun hE =>
    existsSet (locAnd_univ_finset_eq hE) fun α _ => inPolar_pointOf_and_dependsOnRV h hG ((isUniform_eq_gt_iff.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).bigSum_eq_bigSum_erase2 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).bigSum_eq_bigSum_erase2 (Finset.mem_univ a) (Finset.mem_univ b) hab, h6, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (bigSum_eq_bigSum4 fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem bigSum_univ_eq_gt_pointOf_mem_mulSum {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → Omega → ZMod (p ^ (j + 1))}
    (hE : IsUniform fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, pDigit p 0 (M a b) = 0) :
    bigSum Finset.univ (fun α => pointOf G (α ∈ s) (mulSum (M α) E)) = bigSum Finset.univ fun α => pointOf G (α ∈ s) (E α) := by
  refine (aux337 s (fun M => IsUniform (fun ω α => mulSum (M α) E ω) ∧
    bigSum Finset.univ (fun α => pointOf G (α ∈ s) (mulSum (M α) E)) = bigSum Finset.univ fun α => pointOf G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, mulSum ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [mulSum, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : mulSum ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * mulSum (M a) E ω := by
      funext ω
      simp [mulSum, Finset.mul_sum, mul_assoc]
    have h6 := eq_gt_mulSum_updateRow M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at h6
    refine ⟨?_, Eq.trans (bigSum_eq_bigSum4 fun α _ => ?_) e⟩
    · simpa only [← h6] using isUniform_eq_gt_update_eq_gt_eq u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun h6 α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, pointOf_eq_gt_mul h hG β ((isUniform_eq_gt_iff.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := isUniform_eq_gt_and h hG s u hab 1 (by simpa only [one_mul] using pointOf2 h hG (by tauto) _ _ (isUniform_eq_gt5 u hab))
      ((eq_gt_mulSum_updateRow M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [mulSum, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := isUniform_eq_gt_and h hG s u hab p (pointOf_eq_gt_add h hG (isUniform_eq_gt5 u hab))
      ((eq_gt_mulSum_updateRow M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [mulSum, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem existsSet_eq_gt_pointOf (g : fn85 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    ExistsSetZeroMem s fun l => pointOf G (c l) (linFormEvensAbbrev (absEqGt g l)) :=
  existsSet (Z := fun l => linFormEvensAbbrev (absEqGt g l)) (absEq_absEq g s) fun l _ => inPolar_pointOf_and_dependsOnRV h hG (isUniform_linForm_absEq2 g l)

theorem bigSum_eq_bigSum_univ (g : fn85 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    bigSumRangeEqGtMem G g s d = bigSum Finset.univ fun α : Fin d => pointOf G ((π α : ℕ) ∈ s) (linFormEvensAbbrev (absEqGt g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [bigSum_eq_bigSum_range_eq_gt_pointOf, ← e]
  exact ExistsSetZeroMem.map _ (existsSet_eq_gt_pointOf h hG g _ _)

theorem bigSum_eq_bigSum2 {g g' : fn85 p j} {s s' : Finset ℕ} {d : ℕ} {finOptionFin : Submodule (ZMod p) (Vec p)}
    (ha : Pred15 g s d finOptionFin) (ha' : Pred15 g' s' d finOptionFin) : bigSumRangeEqGtMem G g' s' d = bigSumRangeEqGtMem G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := aux150 ha ha'
  have := bigSum_univ_eq_gt_pointOf_mem_mulSum h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (isUniform_eq_gt_linForm_absEq g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [bigSum_eq_bigSum_univ h hG g' s' π, bigSum_eq_bigSum_univ h hG g s 1]
  refine (bigSum_eq_bigSum4 fun α _ => ?_).trans (this.trans (bigSum_eq_bigSum4 fun α _ => ?_))
  · simp only [pointOf, hπ, row, linFormEvensAbbrev, linForm_sum_eq_eq, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end NSExistsSetZero
open NSExistsSetZero

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {finOptionFin arg68 : Submodule (ZMod p) (Vec p)} {d : ℕ}
include h hG
theorem one_finOption_eq_bigSum {g : fn85 p j} {s} (ha : Pred15 g s d finOptionFin) : one9 G finOptionFin d = bigSumRangeEqGtMem G g s d := by
  have ex : ∃ logBoolDiv : fn85 p j × Finset ℕ, Pred15 logBoolDiv.1 logBoolDiv.2 d finOptionFin := ⟨(g, s), ha⟩
  rw [one9, dite_eq_left ex]
  exact bigSum_eq_bigSum2 h hG ha ex.choose_spec

end CoreLib.ModP

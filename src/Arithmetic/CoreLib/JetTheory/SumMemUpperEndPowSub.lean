module
public import Arithmetic.CoreLib.JetTheory.AddOneAddOneTruncModAddOne
public import Arithmetic.CoreLib.ModP.Defs
public import Arithmetic.CoreLib.ModP.UpperEndToNNRealDefToNNGe
import Arithmetic.CoreLib.JetTheory.Lemmas4
import Arithmetic.CoreLib.ModP.Lemmas7
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.ModP.FieldEqToNNReal
import Arithmetic.CoreLib.ModP.OmegaImpZero
import Arithmetic.CoreLib.ModP.MulLogAddOne
import all Arithmetic.CoreLib.ModP.Tower
import all Arithmetic.CoreLib.ModP.MulLog

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP

def sumMemUpperEndPowSub (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (upperEnd η l ^ 2 - lo η l ^ 2) / 2
def sumMemUpperEnd (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (upperEnd η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def NonemptyImpMem (𝒥 : CombFintypeImp W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, window η l ⊆ iooDivDef p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, upperEnd η l ≤ lam) → ∃ ζ : NSAbsFinEq.Struct71 W n,
    NSAbsFinEq.AddFintypeDecidableEq ζ (sumMemUpperEndPowSub η Λ) (sumMemUpperEnd η Λ) lam ∧ Struct18 ζ (sumMemUpperEndPowSub η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      IsUniform (fun ω α => E α ω) →
      dist (ζ E a) (NSAbsFinEq.eq21 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * logRatio η))

set_option linter.unusedSectionVars false in
theorem eq353 [W.IsDense] {D : ImpGeZeroImpOmega W} {l : ℝ} (h : ModP.Struct39 p η l) (L : Zero4 D η l) (n : ℕ) :
    ∃ T : Zero3 D n η l, ∀ j, T.G j = (L.G j).up n :=
  EqEq.aux440 h L n

private def eq57 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpen : IsOpen (eq57 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem subset_iooDiv (hI : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) : eq57 η Λ ⊆ iooDivDef p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem zero_lt_sumMem (h : NSGeneralPosition2.ParMemStruct p η Λ) (h6 : Λ.Nonempty) : 0 < sumMemUpperEndPowSub η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) h6
  obtain ⟨-, zeroLt6, ltOneDiv, field51, -⟩ := h.par l hl
  have zero_lt12 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have h8 : lo η l < upperEnd η l := by rw [lo, upperEnd]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem isValid (h : NSGeneralPosition2.ParMemStruct p η Λ) (h6 : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperEnd η l ≤ lam) : IsValid p (fn231 (eq57 η Λ)) lam where
  pf := admissibleWt6 isOpen.measurableSet (subset_iooDiv hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, x2, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l x2))
  pos := (integralMul_mem_window_mem h hl).1 ▸ zero_lt_sumMem h h6

open Classical in
private theorem nonemptyImp [W.IsDense] {D : ImpGeZeroImpOmega W} (S : ImpImp4 D) (h : NSGeneralPosition2.ParMemStruct p η Λ)
    (L : ∀ l : Λ, Zero4 D η l) (𝒥 : CombFintypeImp W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, IsUniform E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    NonemptyImpMem 𝒥 := by
  intro h6 hI lam hl
  have ok := isValid h h6 hI hl
  obtain ⟨pow2, sumMemInvPowMulLogRatio, imp2⟩ := integralMul_mem_window_mem h hl
  have zeta := S.addFintype (n := n) ok.pf ok.le
  have exact := S.exact isOpen (subset_iooDiv hI) ok n
  rw [eq57, pow2] at zeta exact
  rw [sumMemInvPowMulLogRatio] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, IsUniform E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (NSAux15.isUniform_truncMod_comp j.2 hE)).symm
  have steps : AdmissibleWtAndNot_mem p (∑ l ∈ Λ, (lo η l).toNNReal • windowInd η l) := AdmissibleWtAndNot_mem.aux16 fun l hl => (admissibleWt_windowInd3 (hI l hl)).smul _
  rw [S.eq_eqGt_sum_mem hI 𝒥 link hE a]
  exact (S.dist_eqGt_pow_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left imp2 (by positivity))

private theorem NonemptyImpMem.fn271 (c : Core W) {𝒥 : CombFintypeImp c.W' n η Λ} (h : NonemptyImpMem 𝒥) {c3 : CombFintypeImp W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → Omega → ZMod (p ^ n)) a, c3.comb E a = c.fn271 (𝒥.comb E a)) :
    NonemptyImpMem c3 := by
  intro h6 hI lam hl
  obtain ⟨ζ, zeta, exact, imp2⟩ := h h6 hI lam hl
  refine ⟨omitNeZeroTheorem c ζ, addFintype_omitNe c zeta, exact.fn271 c, fun E a hE => ?_⟩
  have eq21 : NSAbsFinEq.eq21 c3 E a = c.fn271 (NSAbsFinEq.eq21 𝒥 E a) := e _ _
  rw [eq21]
  exact (congrArg (· ^ 2) (c.isometry3.dist_eq _ _)).trans_le (imp2 E a hE)

open Classical in
theorem comb_unit_eq_gt_of_exists_combFintype (W : ModPSystem p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : CombFintypeImp W n η Λ, (𝒥.FinOmegaImp ∧ NonemptyImpMem 𝒥) ∧ ∀ l : Λ, ∃ S : Struct63 W n l η, ∀ (j : Fin n) E, IsUniform E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.fn271 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := nonempty_core (ne_zero_and_ne p) W
  obtain ⟨D⟩ := aux457 (W := c.W')
  obtain ⟨S⟩ := aux304 D hp
  have h : ∀ l ∈ Λ, ModP.Struct39 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, Zero4 D η l := fun l => (zero_zero (h l l.2)).some
  choose T hT using fun l : Λ => eq353 (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := comb_unit_eq_gt h hd T hp ⟨h0, h4⟩
  obtain ⟨c3, hK', e'⟩ := c.finOmega_and_fintype_imp 𝒥 hK
  have ex : NonemptyImpMem 𝒥 := nonemptyImp S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨c3, ⟨hK', ex.fn271 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.dimOf Unit, c.g, c.F, tower2 (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.fn271 (e l j E hE))⟩⟩
end Prime

theorem leImp_eq_gt_nonemptyImp {A : GlobalSystem} (d : DegreeFn A) {C} (h : d.Struct65 C) :
    LeImpExists d fun p _ _ _ 𝒥 => NonemptyImpMem (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := predImp_eq_gt_add (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := of_exists_ge (hc.and ((le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega)).and (aux494.and (mul_lam_pow_le 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H tendstoAtTop ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have h8 : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    comb_unit_eq_gt_of_exists_combFintype (p := p) (A.res p) n _ Λ hη h8 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (tendstoAtTop.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logDefFilter ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, fn136, x2, x3⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, fn136, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, x2, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.fn75, Sc.t, Sc.invPow]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h9 : DependsOn (fun ω => E ω ≠ zModDefOmega _ L ω) (I : Set CoordIdx) := fun ω ω' hω => by
      simp only [zModDefOmega, dependsOn_set_coordIdx_iff.2 hI hω, dependsOn_set_coordIdx_iff.2 hI' hω]
    have := x3 ⟨p, h₁, h₂⟩ hp E ⟨hE, (prOf_eq_prOf3 h9).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.invPowDefDef, Sc.t]; linarith)

end CoreLib.JetTheory

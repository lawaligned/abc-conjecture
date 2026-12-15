module

public import Arithmetic.CoreLib.ModP.EqGtZeroOmit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

private theorem dist_pow_eq_dist_pow_add_nrm {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.Struct39 n n' a) (hb : MetricCone.Struct39 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + nrm n ^ 2 + 2 * (inner_ n a - inner_ n b) := by
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ _ b, MetricCone.Struct39.inner__add_inner__inner_ h ha hb, inner__eq_inner_ b a, inner__eq_inner_ n, inner__eq_inner_ n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ}

private theorem admissibleWt_windowInd2 (η l : ℝ) (_ : ℕ) : AdmissibleWt p (windowInd η l) := admissibleWt_windowInd η l
private theorem admissibleWt_one_sub_windowInd3 (η l : ℝ) (_ : ℕ) : AdmissibleWt p (1 - windowInd η l) := (AdmissibleWt.const 1).aux36 (admissibleWt_windowInd (p := p) η l).1

private theorem eqGt_eq_ofRV_and {j : ℕ} {L : Omega → ZMod (p ^ j)} (hL : IsUniform L) :
    eqGtOneSubWindowInd D η l j L ⊞₂ eqGtWindowInd D η l j L = ofRV W L ∧ inner_ (eqGtOneSubWindowInd D η l j L) (eqGtWindowInd D η l j L) = 0 := by
  have cases : ∀ μ, windowInd η l μ = 0 ∨ windowInd η l μ = 1 := fun μ => by by_cases h : μ ∈ window η l <;> simp [windowInd, h]
  obtain ⟨add, -, prod⟩ := add_eq_and_smul (D := D) (admissibleWt_one_sub_windowInd3 η l) (admissibleWt_windowInd2 η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← eq_gt_one_eq_ofRV (D := D) hL]
    refine congrArg (fn244 D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : Omega → ZMod (p ^ (n + 1))} (hE : IsUniform (paired E E'))
private def eqGtOneZMod (E E' : Omega → ZMod (p ^ (n + 1))) : Omega → ZMod (p ^ (n + 1)) := eqGtZeroOmit E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem eqGt_eq_eqGt2 (E E' : Omega → ZMod (p ^ (n + 1))) : eqGtOneZMod E E' = eqGtOneZMod E' E := by
  refine funext fun ω => (bijective_zMod_pow_fin_eq_gt_pDigit _).1 (funext fun i => ?_)
  refine (congrFun (pDigit_comp_eqGt_eq E E' _ i.2) ω).trans (.trans ?_ (congrFun (pDigit_comp_eqGt_eq E' E _ i.2) ω).symm)
  simp [absInftyEq, add_comm]

include hE
omit [W.IsDense] in
private theorem isUniform_paired_eqGt_and : IsUniform (paired (eqGtOneZMod E E') E') ∧ IsUniform (paired (eqGtOneZMod E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  exact ⟨isUniform_paired_eqGt_absInfty _ hE, eqGt_eq_eqGt2 E E' ▸ isUniform_paired_eqGt_absInfty _ (isUniform_paired_iff_isUniform.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem bigSum_eq_bigSum_eqGt : bigSumUnivEq W _ ![E, E'] = bigSumUnivEq W _ ![eqGtOneZMod E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  rw [eqGt_eq_eqGt2]
  refine .trans ?_ ((leTrunc_eqGt_absInfty E' E (1 : ZMod p)).fn28 (isUniform_eq_gt5.2 (isUniform_paired_iff_isUniform.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [bigSumUnivEq, bigSumUnivEq, bigSum_univ_eq_zero, bigSum_univ_eq_zero, eq70]
  rfl

private theorem eqGt_eq_zero_and {𝒦 : Set W.M.F} (h6 : FlatZeroMemAdmissibleWt D ![E, E'] 𝒦) : ∃ Y', eqGtWindowInd D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, DependsOnRV E x → MetricCone.Struct39 (eqGtWindowInd D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, MetricCone.Struct39 (eqGtWindowInd D η l _ E') Y' x) ∧
    MetricCone.Struct39 (eqGtWindowInd D η l _ E') Y' (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) := by
  obtain ⟨T, -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := isUniform_paired_iff_isUniform.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_and hE).1
  have h₃₁ := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_and hE).2).2.2
  have e3 : EqvIsUniformImp (eqGtWindowInd D η l (n + 1)) := eqvIs4 (admissibleWt_windowInd2 η l)
  have e4 : EqvIsUniformImp (eqGtOneSubWindowInd D η l (n + 1)) := eqvIs4 (admissibleWt_one_sub_windowInd3 η l)
  have ker : ∀ ω ω', paired E E' ω = paired E E' ω' ↔ paired (eqGtOneZMod E E') E' ω = paired (eqGtOneZMod E E') E' ω' := fun ω ω' => by
    have := (leTrunc_eqGt_absInfty E E' (1 : ZMod p)).botEq ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, InPolar z ∧ B.Supported z := fun z hz => ⟨h6.inPolar z hz, ((h6.fix z hz).mono (Z' := paired E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have h8 : eqGtWindowInd D η l _ E ∈ 𝒦 ∧ eqGtWindowInd D η l _ E' ∈ 𝒦 := ⟨h6.fn244 (admissibleWt_windowInd2 η l) 0, h6.fn244 (admissibleWt_windowInd2 η l) 1⟩
  have h9 : eqGtOneSubWindowInd D η l _ E ∈ 𝒦 ∧ eqGtOneSubWindowInd D η l _ E' ∈ 𝒦 := ⟨h6.fn244 (admissibleWt_one_sub_windowInd3 η l) 0, h6.fn244 (admissibleWt_one_sub_windowInd3 η l) 1⟩
  have mF : ofRV W E ∈ 𝒦 := (eqGt_eq_ofRV_and (D := D) (η := η) (l := l) h₁).1 ▸ h6.flat.box _ h9.1 _ h8.1
  have x3 := h6.flat.box _ mF _ h9.2
  have sum : eqGtWindowInd D η l _ E' ⊞₂ (ofRV W E ⊞₂ eqGtOneSubWindowInd D η l _ E') = B.top W := by
    rw [eq70, h6.flat.eq520 mF h9.2 h8.2, (eqGt_eq_ofRV_and h₂).1, hB.top, (ofRV_paired_eq_ofRV h₁₂).1]
  obtain ⟨opposite2, -, -, pred5⟩ := aux6 (on _ h8.2) (on _ x3) sum
  simp only [opposite2.eq_pred_iff] at pred5
  refine ⟨_, opposite2, fun x hx => (pred5 x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (pred5 x (on x hx).2).2 ?_, (pred5 _ (((e4.eqv.dependsOnRV h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := inner__add_inner__inner_ x (ofRV W E) (eqGtOneSubWindowInd D η l _ E')
    rw [inner__eq_inner_ x (eqGtOneSubWindowInd ..), inner__eq_zero8 h₁₂.symm (e4.inPolar _ h₂) (e4.eqv.dependsOnRV h₂) hx] at this
    rw [hB.top, (inner__ofRV_paired_eq h₁₂ hx).1, inner__eq_inner_ x (eqGtWindowInd ..), inner__eq_zero8 h₁₂.symm (e3.inPolar _ h₂) (e3.eqv.dependsOnRV h₂) hx]
    linarith
  · rw [← sum, h6.flat.add _ h8.2 _ x3 _ hx]
  ·
    obtain ⟨x2, h'⟩ := flatZero D (isUniform_eq_gt5.2 (isUniform_paired_eqGt_and hE).1)
    have neImpImp : ∀ {Z : Omega → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (eqGtOneZMod E E') Z → DependsOnRV Z y →
        inner_ (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) y = 0 := fun h => inner__eq_zero8 h (e4.inPolar _ h₃) (e4.eqv.dependsOnRV h₃)
    have aux38 : eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ⊞₂ eqGtOneSubWindowInd D η l _ E' = eqGtOneSubWindowInd D η l _ E ⊞₂ eqGtOneSubWindowInd D η l _ E' := by
      rw [eqGtOneSubWindowInd, eqGtOneZMod]
      exact eqGt_absInfty_eq _ hE (admissibleWt_one_sub_windowInd3 η l)
    have e₁ : inner_ (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) (B.top W) = nrm (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) ^ 2 := by
      have h11 : eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ∈ x2 := h'.fn244 (admissibleWt_one_sub_windowInd3 η l) 0
      have mY' : eqGtWindowInd D η l _ (eqGtOneZMod E E') ∈ x2 := h'.fn244 (admissibleWt_windowInd2 η l) 0
      have top : B.top W = ofRV W (paired (eqGtOneZMod E E') E') :=
        hB.top.trans (ofRV_eq_ofRV3 (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (inner__ofRV_paired_eq h₃₂ (e4.eqv.dependsOnRV h₃)).1,
        ← (eqGt_eq_ofRV_and (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ h11 _ mY' _ h11, inner__eq_nrm_pow2,
        (eqGt_eq_ofRV_and h₃).2, add_zero]
    have e₂ := inner__add_inner__inner_ (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) (eqGtWindowInd D η l _ E) (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ⊞₂ eqGtOneSubWindowInd D η l _ E')
    have e₃ := inner__add_inner__inner_ (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) (eqGtOneSubWindowInd D η l _ E')
    rw [inner__eq_nrm_pow2, neImpImp h₃₂ (e4.eqv.dependsOnRV h₂)] at e₃
    rw [neImpImp h₃₁ (e3.eqv.dependsOnRV h₁)] at e₂
    rw [e₁, neImpImp h₃₂ (e3.eqv.dependsOnRV h₂), ← (eqGt_eq_ofRV_and (D := D) (η := η) (l := l) h₁).1, eq70 (eqGtOneSubWindowInd D η l _ E),
      h6.flat.eq520 h8.1 h9.1 h9.2, ← aux38]
    linarith

private theorem nrm_smul_eqGt_sub (c ϱ t : ℝ≥0) {x : W.M.F} (hx : DependsOnRV E x) :
    (nrm (c • eqGtWindowInd D η l _ E) - nrm x) ^ 2 + nrm (c • eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) ^ 2 + nrm (ϱ • eqGtWindowInd D η l _ E') ^ 2 ≤
      dist ((c • eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ⊞₂ (c • eqGtWindowInd D η l _ E ⊞₂ ϱ • eqGtWindowInd D η l _ E')) ⊞₂ t • bigSumUnivEq W _ ![E, E'])
        (x ⊞₂ t • bigSumUnivEq W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := isUniform_paired_iff_isUniform.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_and hE).1
  have h₃₁ := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_and hE).2).2.2
  have e3 : EqvIsUniformImp (eqGtWindowInd D η l (n + 1)) := eqvIs4 (admissibleWt_windowInd2 η l)
  have e4 : EqvIsUniformImp (eqGtOneSubWindowInd D η l (n + 1)) := eqvIs4 (admissibleWt_one_sub_windowInd3 η l)
  obtain ⟨𝒦, h6⟩ := flatZero D (isUniform_eq_gt5.2 hE)
  obtain ⟨Y', opposite2, x3, x4, x5⟩ := eqGt_eq_zero_and (η := η) (l := l) hE h6
  have opposite2 := smul_zero2 opposite2 ϱ
  have x6 := (x5.smul c).smul8 ϱ
  have x7 := ((x3 _ (e3.eqv.dependsOnRV h₁)).smul c).smul8 ϱ
  have x8 := ((x4 _ h6.fn28).smul t).smul8 ϱ
  have eq31 := (x3 x hx).smul8 ϱ
  have x9 := x6.box opposite2 x7
  have neImpImp : ∀ {Z : Omega → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → DependsOnRV Z y → inner_ (ϱ • eqGtWindowInd D η l _ E') y = 0 :=
    fun h hy => by rw [inner__smul_eq_mul_inner_, inner__eq_zero8 h.symm (e3.inPolar _ h₂) (e3.eqv.dependsOnRV h₂) hy, mul_zero]
  have x10 := (zeroZero_abs_dependsOnRV_and _).1.smul c _ (e4.eqv.dependsOnRV h₃)
  have x11 := (zeroZero_abs_dependsOnRV_and _).1.smul c _ (e3.eqv.dependsOnRV h₁)
  rw [← MetricCone.Struct39.eq520 opposite2 x6 x7, eq70 _ (t • _), ← MetricCone.Struct39.eq520 opposite2 x8 x9, eq70 (t • _),
    dist_pow_eq_dist_pow_add_nrm opposite2 (x9.box opposite2 x8) (eq31.box opposite2 x8), x9.inner__eq_inner__add_inner_2 opposite2 x8, eq31.inner__eq_inner__add_inner_2 opposite2 x8,
    x6.inner__eq_inner__add_inner_2 opposite2 x7, neImpImp h₃₂ x10, neImpImp h₁₂ x11, neImpImp h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨x2, h'⟩ := flatZero D (isUniform_eq_gt5.2 (isUniform_paired_eqGt_and hE).2)
  have h9 : c • eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ∈ x2 := h'.flat.smul c _ (h'.fn244 (admissibleWt_one_sub_windowInd3 η l) 0)
  have h8 : c • eqGtWindowInd D η l _ E ∈ x2 := h'.flat.smul c _ (h'.fn244 (admissibleWt_windowInd2 η l) 1)
  have mQ : t • bigSumRangeEq2 W _ (eqGtOneZMod E E') ∈ x2 := h'.flat.smul t _ (h'.fn165 0)
  have monotone5 : t • bigSumRangeEq2 W _ E ∈ x2 := h'.flat.smul t _ (h'.fn165 1)
  have x12 := (zeroZero_abs_dependsOnRV_and _).1.smul t _ (inPolar_bigSum_and_dependsOnRV (W := W) h₃).2
  have x13 := (zeroZero_abs_dependsOnRV_and _).1.smul t _ (inPolar_bigSum_and_dependsOnRV (W := W) h₁).2
  have split : t • bigSumUnivEq W _ ![E, E'] = t • bigSumRangeEq2 W _ (eqGtOneZMod E E') ⊞₂ t • bigSumRangeEq2 W _ E := by
    rw [bigSum_eq_bigSum_eqGt hE, bigSumUnivEq, bigSum_univ_eq_zero, smul_eq_smul]
    rfl
  have x14 := h'.flat.box _ h9 _ mQ
  rw [split, h'.flat.eq368 h9 h8 mQ monotone5, eq70 x, ← (dist_eq_dist_and_eq h₃₁ (h'.inPolar _ mQ) x12 x13 hx).2,
    (dist_pow_eq_dist4 h₃₁ (h'.inPolar _ x14) (h'.inPolar _ mQ) (h'.inPolar _ (h'.flat.box _ x14 _ mQ)) ((zeroZero_abs_dependsOnRV_and _).1.box _ x10 _ x12) x12
      ((zeroZero_abs_dependsOnRV_and _).1.box _ x11 _ x13) ((zeroZero_abs_dependsOnRV_and _).1.box _ x13 _ hx)).1, eq70 (c • eqGtOneSubWindowInd ..), dist_comm,
    dist_eq_nrm2, add_comm, add_le_add_iff_left, eq70, ← dist_eq_nrm2 (t • bigSumRangeEq2 W _ E) x,
    ← dist_eq_nrm2 (t • bigSumRangeEq2 W _ E) (c • eqGtWindowInd ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : Struct39 p η l) {G : OmegaImpZMod W (n + 1)} (hG : And3 D η l (n + 1) G) {c ϱ : ℝ≥0} (h10 : c ≤ ϱ)
include h hG h10
private theorem bigSum_smul_ofRV_eq : Eq7 (bigSumUnivEq W _ ![E, E']) (c • ofRV W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ⊞₂ (c • eqGtWindowInd D η l _ E ⊞₂ ϱ • eqGtWindowInd D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := isUniform_paired_iff_isUniform.1 hE
  have h₃ := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_and hE).1).1
  have line : absInftyEq (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [absInftyEq, ZMod.val_one]
  have hL : IsUniform fun ω => E ω + E' ω := line ▸ (isUniform_paired_iff_isUniform.1 (isUniform20 (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, AdmissibleWt p 1 := fun _ => AdmissibleWt.const 1
  have h11 : ∀ L, IsUniform L → fn244 D (n + 1) (c • fun _ => 1) L = c • ofRV W L := fun L hL => by
    rw [(add_eq_and_smul one one c hL).2.1, eq_gt_one_eq_ofRV hL]
  have fn17 : fn244 D (n + 1) (ϱ • fun _ => windowInd η l) E' = ϱ • eqGtWindowInd D η l _ E' :=
    (add_eq_and_smul (admissibleWt_windowInd2 η l) (admissibleWt_windowInd2 η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, AdmissibleWt p γ → ∀ i, AdmissibleWt p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.le20
  have fn282 := fun x y => bigSum_eqGt_absInfty (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (admissibleWt_windowInd2 η l 0))
    (x := x) (y := y)
  specialize fn282 (c • ofRV W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show absInftyEqGtAbs (p := p) E E' (1 : ZMod p) = E' from rfl, h11 _ hL, fn17, ← eqGtOneZMod, h11 _ h₃] at fn282
  have imp2 := fn282 ((zeroZero_abs_dependsOnRV_and _).1.smul c _ (dependsOnRV_ofRV hL.1)) ((zeroZero_abs_dependsOnRV_and _).1.smul ϱ _ (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV h₂))
    (Eq7.aux37 _ _) ((hG.imp2 E' h₂).smul ϱ)
  obtain ⟨𝒦, h6⟩ := flatZero D (isUniform_eq_gt5.2 (isUniform_paired_eqGt_and hE).1)
  have h8 : eqGtWindowInd D η l _ (eqGtOneZMod E E') ∈ 𝒦 ∧ eqGtWindowInd D η l _ E' ∈ 𝒦 := h6.mem_and_mem (admissibleWt_windowInd2 η l)
  have h9 : eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E') ∈ 𝒦 := (h6.mem_and_mem (admissibleWt_one_sub_windowInd3 η l)).1
  have aux38 : eqGtWindowInd D η l _ (eqGtOneZMod E E') ⊞₂ eqGtWindowInd D η l _ E' = eqGtWindowInd D η l _ E ⊞₂ eqGtWindowInd D η l _ E' := by
    rw [eqGtWindowInd, eqGtOneZMod]
    exact eqGt_absInfty_eq _ hE (admissibleWt_windowInd2 η l)
  have flat : c • eqGtWindowInd D η l _ E ⊞₂ ϱ • eqGtWindowInd D η l _ E' = c • eqGtWindowInd D η l _ (eqGtOneZMod E E') ⊞₂ ϱ • eqGtWindowInd D η l _ E' := by
    rw [← add_tsub_cancel_of_le h10, ← smul_eq_add_smul6, ← smul_eq_add_smul6, ← smul_eq_smul, ← smul_eq_smul, aux38]
  rw [flat, ← h6.flat.eq520 (h6.flat.smul c _ h9) (h6.flat.smul c _ h8.1) (h6.flat.smul ϱ _ h8.2), ← smul_eq_smul,
    (eqGt_eq_ofRV_and h₃).1]
  exact imp2

theorem And3.inner__smul_ofRV_eq {x : W.M.F} (hx : DependsOnRV E x) :
    inner_ (c • ofRV W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ nrm (c • G E) * nrm x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := isUniform_paired_iff_isUniform.1 hE
  have h₃ := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_and hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.eq_gt h₁ fun a => Equiv.addRight a
  have field35 := ge_of_tendsto' ((tendsto_ge_zero_eq2 _ _ _).pow 2) fun t => nrm_smul_eqGt_sub (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (bigSum_smul_ofRV_eq hE h hG h10).iInf_eq_iInf6] at field35
  replace field35 := field35.trans (pow_le_pow_left₀ (zero_le_iInf _ _ _) (iInf_le_dist3 _ _ _) 2)
  have e3 : ∀ L, IsUniform L → nrm (eqGtWindowInd D η l _ L) = nrm (G E) := fun L hL => by
    rw [← (hG.imp2 L hL).lawOn.2.1, ← sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _), hG.nrm_pow_eq h hL, hG.nrm_pow_eq h h₁]
  have h11 : nrm (ofRV W fun ω => E ω + E' ω) ^ 2 = nrm (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) ^ 2 + nrm (G E) ^ 2 := by
    have := nrm_pow_eq_nrm_pow_add_nrm (eqGtOneSubWindowInd D η l _ (eqGtOneZMod E E')) (eqGtWindowInd D η l _ (eqGtOneZMod E E'))
    rw [(eqGt_eq_ofRV_and h₃).1, (eqGt_eq_ofRV_and h₃).2, e3 _ h₃, nrm_ofRV_pow_eq h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (nrm_ofRV_pow_eq hL.1).trans (hL.H.trans this)
  have neImpImp : inner_ (ofRV W fun ω => E ω + E' ω) (G E') = 0 :=
    inner__eq_zero8 ind (inPolar_ofRV3 hL.1) (dependsOnRV_ofRV hL.1) (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV h₂)
  rw [dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_inner_, neImpImp] at field35
  simp only [nrm_smul_eq_mul_nrm, mul_pow, h11, e3 _ h₁, e3 _ h₂, (hG.imp2 E' h₂).lawOn.2.1] at field35 ⊢
  nlinarith

end CoreLib.ModP

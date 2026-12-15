module

public import Arithmetic.CoreLib.ModP.BigSumAddOneBigSumUnivBigSumUniv
public import Arithmetic.CoreLib.ModP.InnerEqGtEqSumMemInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense]

section Struct21
variable (D : ImpGeZeroImpOmega W) {e e' : Omega → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem isUniform_linForm3 (ι : ℕ ↪ ℕ) {d : Vec p} (hd : d ≠ 0) : IsUniform (linForm p ι d) :=
  (isUniform_eq_gt_iff.1 (isUniform_eq_gt_linForm2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem isFin (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : RenSmulEq u) : (D.B ι).IsFinCovecImpNe u := by
  refine (D.B ι).isFin4 (fun d hd => ?_) fun φ hφ => ?_
  · have isUniform := isUniform_linForm3 ι hd
    rw [D.link ι 1 d (AdmissibleWt.const 1) hd, D.one _ isUniform, inner__eq_inner_,
      (inPolar_ofRV3 isUniform.1).inner__eq_zero3 ((dependsOnRV_ofRV isUniform.1).existsSupported isUniform.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (linFormOneNamespace ι i φ) (rangeImageEq p ι i : Set CoordIdx) := fun _ _ e =>
      funext fun d => dependsOn_linForm_rangeImage_set ι d.2.1 e
    let B := Struct4.oneEq (rangeImageEq p ι i)
    have on : B.Supported (ofRV W (linFormOneNamespace ι i φ)) := (dependsOnRV_ofRV ⟨_, dep⟩).on (dependsOn_set_coordIdx_iff.1 dep)
    have neg : B.sub6 W = leSubTopDef W (rangeImageEq p ι i) := one_smul _ _
    have inPolar := (inPolar_smul_and_inPolar B.opposite2 ⟨B.inPolar.1, B.supported_top.1.existsSupported⟩ ⟨B.inPolar.2, B.supported_top.2.existsSupported⟩ (inPolar_ofRV3 ⟨_, dep⟩)
      (Struct4.pred_top_sub2 on) 1).2
    rw [one_smul] at inPolar
    rw [D.leImpSingle ι φ i hi hφ.1, ← neg, inner__eq_inner_, inPolar.inner__eq_zero3 ((zeroZero_abs_supported_and B).1.box _ on _ B.supported_top.2).existsSupported hu]

omit [W.IsDense] in
private theorem linearIndependent_zMod_single_zero_one_vec :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem eq550 (he : IsUniform (paired e e')) : ∃ (g : Ren) (B : FinSystemZeroFbarMassTotalOf p W.M), B.m = D.m ∧
    (∀ u, RenSmulEq u → B.IsFinCovecImpNe u) ∧ ∀ γ, AdmissibleWt p γ → ∀ C s, eqGtEq5 p C (fun v => D.field118 γ (absInftyEq e e' v)) s =
      g • eqGtEq5 p C (fun v => B.F γ (absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : IsUniform (paired (coordOf p 0) (coordOf p 1)) := isUniform_eq_gt5.1 (by
    convert isUniform_eq_gt_coordOf2 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : permute g (coordOf p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : permute g (coordOf p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.eq67 ι, fun u => isFin D ι, fun γ hγ C s => ?_⟩
  rw [smul_eqGt_eq_eqGt_eq_gt_smul]
  refine eqGt_eq_eqGt8 (fun v _ => ?_) s
  have line : linForm p ι (absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = absInftyEq (coordOf p 0) (coordOf p 1) v := by
    cases v with
    | infty => exact linForm_single_one_eq ι 1
    | coe s => simp only [absInftyEq3, absInftyEq, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt, linForm_single_one_eq, ZMod.natCast_zmod_val]; rfl
  have ne : absInftyEq3 p (Finsupp.single 0 1 : Vec p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [absInftyEq3]
    | coe s => exact fun h => by simpa [absInftyEq3] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (isUniform_paired_iff_isUniform.1 (isUniform20 hc v).1).1]
  cases v <;> rfl

variable (he : IsUniform (paired e e')) (hγ : AdmissibleWt p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem nrm_eqGt_eq_gt : nrm (eqGtEq5 p C (fun v => D.field118 γ (absInftyEq e e' v)) s) ^ 2 =
    ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := eq550 D he
  rw [h γ hγ, ← inner__eq_nrm_pow2, inner_SmulEqInner_, inner__eq_nrm_pow2, (nrm_eqGt_eq_gt_of_exists C).choose_spec.2.2 _ B _ _ linearIndependent_zMod_single_zero_one_vec γ hγ, hm]
theorem eqGt_eq_gt_field (hγ' : AdmissibleWt p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    eqGtEq5 p C (fun v => D.field118 (γ + γ') (absInftyEq e e' v)) s =
      eqGtEq5 p C (fun v => D.field118 γ (absInftyEq e e' v)) s ⊞₂ eqGtEq5 p C (fun v => D.field118 γ' (absInftyEq e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := eq550 D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.eqGt_eq_gt_add_absInfty_eq_eqGt linearIndependent_zMod_single_zero_one_vec hγ hγ' h0, smulEqSmul]
theorem inPolar_eqGt_eq_gt : InPolar (eqGtEq5 p C (fun v => D.field118 γ (absInftyEq e e' v)) s) := by
  classical
  obtain ⟨g, B, -, aux25, h⟩ := eq550 D he
  rw [h γ hγ]
  refine InPolar.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [eqGt_empty_eq_zero, inner__zero_eq_zero4]
  have := (B.eqGt_eq_gt_absInfty_eq_eqGt linearIndependent_zMod_single_zero_one_vec hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [aux25 u hu, B.coneClosed_abs_isFin.cone.zero]) s).2
  rw [eqGt_eq9 ha fun v _ fn94 => ite_eq_right fn94, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem dependsOnRV_paired_field_absInfty (v : OnePoint (ZMod p)) : DependsOnRV (paired e e') (D.field118 γ (absInftyEq e e' v)) :=
  ((D.eqv γ hγ).dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform20 he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((isUniform20 he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem dependsOnRV_paired_eqGt_eq : DependsOnRV (paired e e') (eqGtEq5 p C (fun v => D.field118 γ (absInftyEq e e' v)) s) :=
  (coneClosed_abs_dependsOnRV _).fib C _ s fun v _ => dependsOnRV_paired_field_absInfty D he hγ v
theorem field_absInfty_field_absInfty : D.field118 γ (absInftyEq e e' s) ⊞₂ D.field118 γ (absInftyEqGtAbs e e' s) = D.field118 γ e ⊞₂ D.field118 γ e' := by
  cases s with
  | infty => exact eq70 _ _
  | coe s =>
    simpa only [absInftyEq, absInftyEqGtAbs, nsmul_eq_mul] using
      Le.smul_mul2 (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end Struct21

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem FlatZeroMemAdmissibleWt.mem_and_mem {D : ImpGeZeroImpOmega W} {E₁ E₂ : Omega → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : FlatZeroMemAdmissibleWt D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) : ModP.fn244 D n γ E₁ ∈ 𝒦 ∧ ModP.fn244 D n γ E₂ ∈ 𝒦 :=
  ⟨h.fn244 hγ 0, h.fn244 hγ 1⟩
def eqGt9 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def eqGtZeroOmit (E₁ E₂ : Omega → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : Omega → ZMod (p ^ n) :=
  ofBijectiveSymmFin (eqGt9 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem isUnit_eqGt3 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (eqGt9 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [eqGt9]
omit [Fact p.Prime] in
theorem mulSum_eqGt_zero_eq {R : Type} [CommRing R] (E₁ E₂ : Omega → R) (s : OnePoint (ZMod p)) :
    mulSum (eqGt9 R s 0) ![E₁, E₂] = absInftyEq E₁ E₂ s ∧ mulSum (eqGt9 R s 1) ![E₁, E₂] = absInftyEqGtAbs E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [mulSum, eqGt9, absInftyEq, absInftyEqGtAbs]

variable (E₁ E₂ : Omega → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem eqGt_eq_mulSum_eqGt (i : ℕ) (α : Fin 2) :
    eqGtPDigit i (eqGt9 _ s α) ![E₁, E₂] = mulSum (eqGt9 _ s α) ![pDigit p i ∘ E₁, pDigit p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, eqGtPDigit, mulSum, eqGt9, pDigit_zero_eq_castHom_dvd_pow_self]
theorem pDigit_comp_eqGt_eq {i : ℕ} (hi : i < n + 1) :
    pDigit p i ∘ eqGtZeroOmit E₁ E₂ s = absInftyEq (pDigit p i ∘ E₁) (pDigit p i ∘ E₂) s := by
  rw [eqGtZeroOmit, pDigit_comp_ofBijective_eq _ _ hi, eqGt_eq_mulSum_eqGt, (mulSum_eqGt_zero_eq _ _ s).1]
omit [Fact p.Prime] in
theorem pDigit_comp_absInfty_eq (i : ℕ) : pDigit p i ∘ absInftyEqGtAbs E₁ E₂ s = absInftyEqGtAbs (pDigit p i ∘ E₁) (pDigit p i ∘ E₂) s := by
  cases s <;> rfl
private theorem eq_gt_ofBijective_eqGt :
    (fun α => ofBijectiveSymmFin (eqGt9 _ s α) ![E₁, E₂]) = ![eqGtZeroOmit E₁ E₂ s, absInftyEqGtAbs E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (bijective_zMod_pow_fin_eq_gt_pDigit _).1 (funext fun i => ?_)⟩)
  have := pDigit_comp_ofBijective_eq (eqGt9 _ s 1) ![E₁, E₂] i.2
  rw [eqGt_eq_mulSum_eqGt, (mulSum_eqGt_zero_eq _ _ s).2, ← pDigit_comp_absInfty_eq] at this
  exact congrFun this ω
theorem leTrunc_eqGt_absInfty : LeTruncModEq ![E₁, E₂] ![eqGtZeroOmit E₁ E₂ s, absInftyEqGtAbs E₁ E₂ s] :=
  eq_gt_ofBijective_eqGt E₁ E₂ s ▸ leTrunc_eq_gt_ofBijective _ (isUnit_eqGt3 _ s)

variable {E₁ E₂} {D : ImpGeZeroImpOmega W} (hE : IsUniform (paired E₁ E₂))
include hE
theorem isUniform_paired_eqGt_absInfty : IsUniform (paired (eqGtZeroOmit E₁ E₂ s) (absInftyEqGtAbs E₁ E₂ s)) :=
  isUniform_eq_gt5.1 ((leTrunc_eqGt_absInfty E₁ E₂ s).isUniform (isUniform_eq_gt5.2 hE))
theorem isUniform_paired_pDigit_comp {i : ℕ} (hi : i < n + 1) : IsUniform (paired (pDigit p i ∘ E₁) (pDigit p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  exact isUniform_paired_iff_isUniform.2 ⟨h₁.comp (cardDiv_pDigit_zMod_pow hi), h₂.comp (cardDiv_pDigit_zMod_pow hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem bigSum_eqGt_absInfty (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i))
    {x y : W.M.F} (hx : DependsOnRV (absInftyEq E₁ E₂ s) x) (hy : DependsOnRV (absInftyEqGtAbs E₁ E₂ s) y)
    (e3 : Eq7 (bigSumRangeEq2 W _ (absInftyEq E₁ E₂ s)) x (fn244 D _ γ (absInftyEq E₁ E₂ s)))
    (ny : Eq7 (bigSumRangeEq2 W _ (absInftyEqGtAbs E₁ E₂ s)) y (fn244 D _ γ' (absInftyEqGtAbs E₁ E₂ s))) :
    Eq7 (bigSumUnivEq W _ ![E₁, E₂]) (x ⊞₂ y) (fn244 D _ γ (eqGtZeroOmit E₁ E₂ s) ⊞₂ fn244 D _ γ' (absInftyEqGtAbs E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := mulSum_eqGt_zero_eq E₁ E₂ s
  have := bigSum_add_one_bigSum_univ_bigSum_univ (D := D) (isUniform_eq_gt5.2 hE) (isUnit_eqGt3 _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ e3, l₁ ▸ ny⟩) hp
  rwa [bigSum_univ_eq_zero, bigSum_univ_eq_zero, congrFun (eq_gt_ofBijective_eqGt E₁ E₂ s) 1] at this
theorem eqGt_absInfty_eq {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, AdmissibleWt p (δ i)) :
    fn244 D _ δ (eqGtZeroOmit E₁ E₂ s) ⊞₂ fn244 D _ δ (absInftyEqGtAbs E₁ E₂ s) = fn244 D _ δ E₁ ⊞₂ fn244 D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : Omega → ZMod (p ^ (n + 1))}, IsUniform (paired L₁ L₂) → fn244 D _ δ L₁ ⊞₂ fn244 D _ δ L₂ =
      bigSum (Finset.range (n + 1)) fun i => D.field118 (δ i) (pDigit p i ∘ L₁) ⊞₂ D.field118 (δ i) (pDigit p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := flatZero D (isUniform_eq_gt5.2 hL)
    exact (h.flat.bigSum_eq_bigSum_eq_gt (fun i hi => h.field118 (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.field118 (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (isUniform_paired_eqGt_absInfty s hE)]
  refine bigSum_eq_bigSum4 fun i hi => ?_
  rw [pDigit_comp_eqGt_eq _ _ _ (Finset.mem_range.1 hi), pDigit_comp_absInfty_eq,
    field_absInfty_field_absInfty D (isUniform_paired_pDigit_comp hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end CoreLib.ModP

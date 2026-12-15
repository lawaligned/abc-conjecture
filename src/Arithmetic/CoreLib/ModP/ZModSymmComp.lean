module

public import Arithmetic.CoreLib.ModP.EqvIsSumIsUniform
public import Arithmetic.CoreLib.ModP.NrmEqGtPowLeMulCardMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity

section Prod
variable {K : Type} [Field K] {W : FieldSystem K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def fn169 (x : (Omega → Γ) → W.M.F) (y : (Omega → Δ) → W.M.F) (e : Omega → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem isUniform_comp_and_isUniform {e : Omega → Γ × Δ} (he : IsUniform e) :
    IsUniform (Prod.fst ∘ e) ∧ IsUniform (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := isUniform_paired_iff_isUniform.1 he

variable [W.IsDense]
theorem inPolar10 {x : (Omega → Γ) → W.M.F} {y : (Omega → Δ) → W.M.F} (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) {e : Omega → Γ}
    {e' : Omega → Δ} (he : IsUniform (paired e e')) : InPolar (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := isUniform_paired_iff_isUniform.1 he
  (projAbs_eq_projAbs_and i (hx.inPolar e u) (hx.eqv.dependsOnRV u) (hy.eqv.dependsOnRV u')).2 (hy.inPolar e' u')
omit [W.IsDense] in
theorem dependsOnRV_paired {x : (Omega → Γ) → W.M.F} {y : (Omega → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : Omega → Γ}
    {e' : Omega → Δ} (he : IsUniform (paired e e')) : DependsOnRV (paired e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := isUniform_paired_iff_isUniform.1 he
  (zeroZero_abs_dependsOnRV_and _).1.box _ ((hx.dependsOnRV u).mono (factorsThru_paired3 e e')) _ ((hy.dependsOnRV u').mono (factorsThru_paired e e'))

theorem eqvIs9 {x : (Omega → Γ) → W.M.F} {y : (Omega → Δ) → W.M.F} (hx : EqvIsUniformImp x) (hy : EqvIsUniformImp y) : EqvIsUniformImp (fn169 x y) where
  eqv g e he := by
    rw [fn169, smulEqSmul, hx.eqv g _ (isUniform_comp_and_isUniform he).1, hy.eqv g _ (isUniform_comp_and_isUniform he).2.1]; rfl
  inPolar e he := inPolar10 hx hy he
omit [W.IsDense] in
theorem eqvIs_eq_gt_smul2 {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) (c : ℝ≥0) : EqvIsUniformImp fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  inPolar e he := (hx.inPolar e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem aux393 {x x' : (Omega → Γ) → W.M.F} {y y' : (Omega → Δ) → W.M.F} (hx : EqvIsUniformImp x) (hx' : EqvIsUniformImp x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (fn169 x y) (fn169 x' y') := by
  have eq365 : ∀ e e', IsUniform (paired e e') → fn169 x y e ⊞₂ fn169 x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      IsUniform (paired (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ IsUniform (paired (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := isUniform_comp_and_isUniform (he.comp (cardDiv (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change IsUniform (paired (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change IsUniform (paired (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(dist_pow_eq_dist4 i (hx.inPolar _ (isUniform_comp_and_isUniform u).1) (hx'.inPolar _ (isUniform_comp_and_isUniform u).2.1) (inPolar10 hx hx' u)
      ((hx.eqv.dependsOnRV (isUniform_comp_and_isUniform u).1).mono (factorsThru _ _)) ((hx'.eqv.dependsOnRV (isUniform_comp_and_isUniform u).2.1).mono (factorsThru _ _))
      ((hy.dependsOnRV (isUniform_comp_and_isUniform u').1).mono (factorsThru _ _))
      ((hy'.dependsOnRV (isUniform_comp_and_isUniform u').2.1).mono (factorsThru _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := isUniform_paired_iff_isUniform.1 he
  have sh := Indep.eq_gt u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, powMulAddPowAdd⟩ := eq365 e e' he
  rw [e₂, (eq365 (fun ω => e ω + e' ω) e' (isUniform_paired_iff_isUniform.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ powMulAddPowAdd]
  rfl

theorem EqvIsSumIsUniform.fn169 {θ : ℝ≥0} {M P : (Omega → Γ) → W.M.F} {M' P' : (Omega → Δ) → W.M.F} (h : EqvIsSumIsUniform θ M P)
    (h' : EqvIsSumIsUniform θ M' P') : EqvIsSumIsUniform θ (fn169 M M') (fn169 P P') := by
  have top : ∀ e : Omega → Γ × Δ, IsUniform e → NSFn2.fn169 (fun e => θ • ofRV W e) (fun e => θ • ofRV W e) e = θ • ofRV W e :=
    fun e he => by rw [NSFn2.fn169, ← smul_eq_smul, ← (ofRV_paired_eq_ofRV (isUniform_comp_and_isUniform he).2.2).1]; rfl
  refine ⟨eqvIs9 h.eqvIs2 h'.eqvIs2, eqvIs9 h.fn98 h'.fn98, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := isUniform_comp_and_isUniform he
    rw [← top e he, NSFn2.fn169, NSFn2.fn169, NSFn2.fn169, ← h.sum _ u, ← h'.sum _ u']
    exact (dist_pow_eq_dist4 i (h.fn98.inPolar _ u) (h.eqvIs2.inPolar _ u) (h.sum _ u ▸ (inPolar_ofRV3 u.1).smul θ) (h.fn98.eqv.dependsOnRV u)
      (h.eqvIs2.eqv.dependsOnRV u) (h'.fn98.eqv.dependsOnRV u') (h'.eqvIs2.eqv.dependsOnRV u')).2.2
  · beta_reduce
    rw [← top e' (isUniform_comp_and_isUniform he).2.1]
    exact aux393 h.eqvIs2 (eqvIs_eq_gt_smul2 eqvIs_ofRV_omega_imp θ) h'.eqvIs2.eqv (eqvIs_eq_gt_smul2 eqvIs_ofRV_omega_imp θ).eqv h.le h'.le e e' he
  · rw [NSFn2.fn169, NSFn2.fn169, ← h.neg _ (isUniform_comp_and_isUniform he).1, ← h'.neg _ (isUniform_comp_and_isUniform he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n : ℕ}
def zMod (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit n)
def smulSmulTheorem (c c' : ZMod p) (L L' : Omega → ZMod (p ^ n)) : Omega → ZMod (p ^ n) := fun ω =>
  (zMod p n).symm (c • zMod p n (L ω) + c' • zMod p n (L' ω))

theorem pDigit_symm_eq (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : pDigit p i ((zMod p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zMod p n).apply_symm_apply v) ⟨i, hi⟩
theorem pDigit_comp_smulSmul_eq (c c' : ZMod p) (L L' : Omega → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    pDigit p i ∘ smulSmulTheorem c c' L L' = fun ω => c * pDigit p i (L ω) + c' * pDigit p i (L' ω) :=
  funext fun _ => pDigit_symm_eq _ hi
theorem isUniform_paired_smulSmul {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : Omega → ZMod (p ^ n)} (h : IsUniform (paired L L')) :
    IsUniform (paired (smulSmulTheorem c c' L L') L') :=
  isUniform_comp h (f := fun x => ((zMod p n).symm (c • zMod p n x.1 + c' • zMod p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (zMod p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((zMod p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem isUniform_paired4 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : Omega → Γ} {e' : Omega → Δ} (h : IsUniform (paired e e')) :
    IsUniform (paired e' e) := isUniform_comp h Prod.swap_bijective
theorem isUniform_pDigit_comp {L L' : Omega → ZMod (p ^ n)} (h : IsUniform (paired L L')) {i : ℕ} (hi : i < n) :
    IsUniform (paired (pDigit p i ∘ L) (pDigit p i ∘ L')) :=
  let ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 h
  isUniform_paired_iff_isUniform.2 ⟨u.comp (cardDiv_pDigit_zMod_pow hi), u'.comp (cardDiv_pDigit_zMod_pow hi), ind.mono (factorsThru _ _) (factorsThru _ _)⟩
theorem isUniform_fin_eq_gt {Γ : Type} [Fintype Γ] {e e' : Omega → Γ} (h : IsUniform (paired e e')) :
    IsUniform fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (cardDiv (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : ImpGeZeroImpOmega W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : Omega → ZMod (p ^ n)}
theorem field_eq_gt_mul_add_mul_field {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : Omega → ZMod p} (he : IsUniform (paired e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.field118 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.field118 γ' e' = D.field118 γ e ⊞₂ D.field118 γ' e' := by
  obtain ⟨u, u', i⟩ := isUniform_paired_iff_isUniform.1 he
  have sh := Indep.eq_gt u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).smul_mul2 (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (isUniform_paired_iff_isUniform.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.twistBy hγ u hc] using this

theorem eq_bigSum_range_eq (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i)) (h : IsUniform (paired L L')) :
    fn244 D n γ L ⊞₂ fn244 D n γ' L' =
      bigSum (Finset.range n) fun i => D.field118 (γ i) (pDigit p i ∘ L) ⊞₂ D.field118 (γ' i) (pDigit p i ∘ L') := by
  have u := h.comp (cardDiv (((zMod p n).prodCongr (zMod p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => pDigit p i ∘ L) fun i => pDigit p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact bigSum_eq_bigSum_eq_gt flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem smulSmul_eq (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : IsUniform (paired L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : fn244 D n γ (smulSmulTheorem c c' L L') ⊞₂ fn244 D n γ' L' = fn244 D n γ L ⊞₂ fn244 D n γ' L' := by
  rw [eq_bigSum_range_eq D hγ hγ' h, eq_bigSum_range_eq D hγ hγ' (isUniform_paired_smulSmul hc c' h)]
  refine bigSum_eq_bigSum4 fun i hi => ?_
  rw [pDigit_comp_smulSmul_eq c c' L L' (Finset.mem_range.1 hi)]
  exact field_eq_gt_mul_add_mul_field D (hγ i) (hγ' i) (hle i) (isUniform_pDigit_comp h (Finset.mem_range.1 hi)) hc c'

theorem eq261 (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : IsUniform L) : fn244 D n γ L = fn244 D n γ' L := by
  refine bigSum_eq_bigSum4 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (cardDiv_pDigit_zMod_pow (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.isFiniteMeasure_and_ico_one.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem eq_gt_eq_zero_eq_field_pDigit {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : IsUniform L) :
    fn244 D n (fun i => if i = m then a else 0) L = D.field118 a (pDigit p m ∘ L) := by
  rw [fn244, bigSum_eq3 (Finset.mem_range.2 hm) fun i hi h6 => by
    rw [ite_eq_right h6, D.trivObj (hL.comp (cardDiv_pDigit_zMod_pow (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem zero_eq_zero19 (hL : IsUniform L) : fn244 D n 0 L = 0 :=
  bigSum_eq_zero fun _ hi => D.trivObj (hL.comp (cardDiv_pDigit_zMod_pow (Finset.mem_range.1 hi)))

theorem eq_gt_eq_smul (θ : ℝ≥0) (hL : IsUniform L) : fn244 D n (fun _ _ => θ) L = θ • ofRV W L := by
  have one : ∀ _ : ℕ, AdmissibleWt p 1 := fun _ => AdmissibleWt.const 1
  rw [← eq_gt_one_eq_ofRV (D := D) hL, ← (add_eq_and_smul one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem add_eq_and_inner__eq_inner__add (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i)) (hδ : ∀ i, AdmissibleWt p (δ i))
    (h6 : ∀ i, AdmissibleWt p (δ' i)) (h : IsUniform (paired L L')) :
    fn244 D n (γ + δ) L ⊞₂ fn244 D n (γ' + δ') L' =
      (fn244 D n γ L ⊞₂ fn244 D n γ' L') ⊞₂ (fn244 D n δ L ⊞₂ fn244 D n δ' L') ∧
    inner_ (fn244 D n γ L ⊞₂ fn244 D n γ' L') (fn244 D n δ L ⊞₂ fn244 D n δ' L') =
      inner_ (fn244 D n γ L) (fn244 D n δ L) + inner_ (fn244 D n γ' L') (fn244 D n δ' L') := by
  obtain ⟨u, u', i⟩ := isUniform_paired_iff_isUniform.1 h
  have e := (add_eq_and_smul (D := D) hγ hδ 1 u).1
  have := dist_pow_eq_dist4 i ((eqvIs4 hγ).inPolar L u) ((eqvIs4 hδ).inPolar L u)
    (e ▸ (eqvIs4 (γ := γ + δ) fun i => (hγ i).add (hδ i)).inPolar L u) ((eqvIs4 (D := D) hγ).eqv.dependsOnRV u)
    ((eqvIs4 (D := D) hδ).eqv.dependsOnRV u) ((eqvIs4 (D := D) hγ').eqv.dependsOnRV u') ((eqvIs4 (D := D) h6).eqv.dependsOnRV u')
  exact ⟨by rw [this.2.2, e, (add_eq_and_smul hγ' h6 1 u').1], this.2.1⟩

def zModSymmComp (D : ImpGeZeroImpOmega W) (γ : ℕ → ℝ → ℝ≥0) (e : Omega → Fin n → ZMod p) : W.M.F := fn244 D n γ ((zMod p n).symm ∘ e)

theorem eqvIs_zMod_eq (hγ : ∀ i, AdmissibleWt p (γ i)) : EqvIsUniformImp (zModSymmComp (n := n) D γ) :=
  ⟨(eqvIs4 hγ).eqv.comp (cardDiv _), fun _ he => (eqvIs4 hγ).inPolar _ (he.comp (cardDiv _))⟩

theorem eqvIs_zMod_eq_gt (hγ : ∀ i, AdmissibleWt p (γ i)) (θ : ℝ≥0) :
    EqvIsSumIsUniform θ (zModSymmComp (n := n) D (γ ⊓ fun _ _ => θ)) (zModSymmComp D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, AdmissibleWt p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, AdmissibleWt p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (AdmissibleWt.const θ).aux36 (hγ i).1
  have top : ∀ e : Omega → Fin n → ZMod p, IsUniform e → fn244 D n (fun _ _ => θ) ((zMod p n).symm ∘ e) = θ • ofRV W e :=
    fun e he => by
      rw [eq_gt_eq_smul D θ (he.comp (cardDiv _)),
        ofRV_eq_ofRV3 (factorsThru e _) fun _ _ h => (zMod p n).symm.injective h]
  refine ⟨eqvIs_zMod_eq D hM, eqvIs_zMod_eq D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [zModSymmComp, zModSymmComp, ← (add_eq_and_smul hP hM 1 (he.comp (cardDiv _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := smulSmul_eq D (L := (zMod p n).symm ∘ e) (L' := (zMod p n).symm ∘ e') hM (fun _ => AdmissibleWt.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (cardDiv ((zMod p n).symm.prodCongr (zMod p n).symm))) one_ne_zero 1
    rwa [top e' (isUniform_comp_and_isUniform he).2.1, show smulSmulTheorem 1 1 ((zMod p n).symm ∘ e) ((zMod p n).symm ∘ e') =
      (zMod p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [smulSmulTheorem]] at this
  · refine bigSum_eq_bigSum4 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.twistBy (hM i) ((he.comp (cardDiv (zMod p n).symm)).comp (cardDiv_pDigit_zMod_pow hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [pDigit_symm_eq _ hi]

end CoreLib.ModP.NSFn2

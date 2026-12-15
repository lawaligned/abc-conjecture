module

public import Arithmetic.CoreLib.ModP.DisjointOneEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSEq16
variable {p : ℕ} [Fact p.Prime]

structure ImpGeZeroImpOmega (W : ModPSystem p) where
  field118 : (ℝ → ℝ≥0) → (Omega → ZMod p) → W.M.F
  eqv : ∀ γ, AdmissibleWt p γ → Eqv (field118 γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → FinSystemZeroFbarMassTotalOf p W.M
  eq67 : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, AdmissibleWt p γ → d ≠ 0 → (B ι).F γ d = field118 γ (linForm p ι d)
  one : ∀ e, IsUniform e → field118 1 e = ofRV W e
  leImpSingle : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = ofRV W (linFormOneNamespace ι i φ) ⊞₂ leSubTopDef W (rangeImageEq p ι i)

private theorem permute_eq {Γ : Type} [Fintype Γ] {E E' : Omega → Γ} (h : IsUniform E) (h' : IsUniform E') :
    ∃ g : Ren, permute g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem ne_zero35 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : ModPSystem p}
theorem aux457 [W.IsDense] : Nonempty (ImpGeZeroImpOmega W) := ⟨{
  field118 γ := existsRenPermute (linForm p (.refl ℕ) (e p 0)) ((aux39 W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (eqv_existsRen_and_existsRen (isUniform_linForm3 (ne_zero35 0)) (dependsOnRV_linForm_aux hγ (ne_zero35 0))).1
  m := (aux39 W (.refl ℕ)).m
  B := aux39 W
  eq67 ι := aux_eq_aux3 W ι _
  link ι _ _ hγ hd := aux_eq_existsRen_linForm hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := permute_eq (isUniform_linForm3 (ι := .refl ℕ) (ne_zero35 0)) hE
    rw [existsRen_permute_eq_smul (dependsOnRV_linForm_aux admissibleWt_one (ne_zero35 0)), aux_one_eq_ofRV_linForm (ne_zero35 0), smul_ofRV_eq_ofRV g (loc_linForm _)]
  leImpSingle _ _ _ h h₀ := aux_one_eq_ofRV h₀ (single_one_eq_zero_of_range_iff.2 h) }⟩

namespace ImpGeZeroImpOmega
variable [W.IsDense] (D : ImpGeZeroImpOmega W) {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
  {e e' : Omega → ZMod p}

section NS414
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem move_eq_field_permute (ι : ℕ ↪ ℕ) (g : Ren) (hγ : AdmissibleWt p γ) {d : Vec p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.field118 γ (permute g (linForm p ι d)) := by
  rw [FinSystemZeroFbarMassTotalOf.move_eq2, D.link ι γ d hγ hd, D.eqv γ hγ g _ (isUniform_linForm3 hd)]
omit [W.IsDense] in
private theorem eq80 (he : IsUniform e) : ∃ B : FinSystemZeroFbarMassTotalOf p W.M, B.m = D.m ∧ ∀ {γ}, AdmissibleWt p γ →
    D.field118 γ e = B.F γ (CoreLib.ModP.e p 0) := by
  obtain ⟨g, rfl⟩ := permute_eq (isUniform_linForm3 (ι := .refl ℕ) (ne_zero35 0)) he
  exact ⟨(D.B _).move g, D.eq67 _, fun hγ => (D.move_eq_field_permute _ g hγ (ne_zero35 0)).symm⟩
omit [W.IsDense] in
private theorem one_eq11 {φ : Covec p} (h₀ : φ ≠ 0) {n : ℕ} (hn : Eq5 (Finset.range n) φ) :
    (D.B ι).H 1 φ = ofRVTheoremCovec W ι (Finset.range n) φ := D.leImpSingle ι φ n (single_one_eq_zero_of_range_iff.1 hn) h₀

private theorem isFin6 {I : Finset CoordIdx} (hI : ∀ l, coordIdx p (ι l) ∉ I) {y : W.M.F} (hy : SupportedIn I y) :
    (D.B ι).IsFinCovecImpNe y := by
  refine (D.B ι).isFin4 (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d admissibleWt_one hd, D.one _ (isUniform_linForm3 hd), inner__eq_inner_, inner__eq_zero22 (disjoint_oneEq fun l _ => hI l)
      (inPolar_ofRV3 (loc_linForm d)) (supportedIn_oneEq_ofRV_linForm subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (range2 hφ).exists
    rw [D.one_eq11 hφ.1 hn, inner__eq_inner_,
      inner__eq_zero22 (disjoint_oneEq fun l _ => hI l) (inPolar_ofRV2 _ φ) (supportedIn_oneEq_ofRV _ φ) hy]
private theorem isFin (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : RenSmulEq y) : (D.B ι).IsFinCovecImpNe y :=
  D.isFin6 (I := ∅) (by simp) fun g _ _ _ => hy g

private def fn118 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] Vec p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end NS414

private theorem mem_ico_one : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.eq67 (.refl ℕ)]
  exact (D.B _).ico_one_eq_zero2

include hγ
theorem eqvIsEqvIsEqvIs : EqvIsUniformImp (D.field118 γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := permute_eq (isUniform_linForm3 (ι := .refl ℕ) (ne_zero35 0)) hE
  rw [← D.move_eq_field_permute _ g hγ (ne_zero35 0), FinSystemZeroFbarMassTotalOf.move_eq2]
  refine InPolar.g (fun y hy => ?_) g
  rw [inner__eq_inner_, ((D.isFin _ hy).field44 hγ).1 _ (ne_zero35 0)]⟩
theorem twistBy (he : IsUniform e) {c : ZMod p} (hc : c ≠ 0) : D.field118 γ (fun ω => c * e ω) = D.field118 γ e := by
  obtain ⟨g, rfl⟩ := permute_eq (isUniform_linForm3 (ι := .refl ℕ) (ne_zero35 0)) he
  rw [← D.move_eq_field_permute _ g hγ (ne_zero35 0), ← FinSystemZeroFbarMassTotalOf.smul_eq5 _ hγ hc, D.move_eq_field_permute _ g hγ (smul_ne_zero hc (ne_zero35 0)), linForm_smul_eq_gt]
  rfl
theorem smul (he : IsUniform e) (c : ℝ≥0) : D.field118 (c • γ) e = c • D.field118 γ e := by
  obtain ⟨B, -, hB⟩ := D.eq80 he
  rw [hB hγ, hB (hγ.smul c), B.zModNeZeroImpSmul hγ c (ne_zero35 0)]
section Two
include hγ'
theorem add (he : IsUniform e) : D.field118 (γ + γ') e = D.field118 γ e ⊞₂ D.field118 γ' e := by
  obtain ⟨B, -, hB⟩ := D.eq80 he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.add_eq15 hγ hγ' (ne_zero35 0)]
theorem inner__eq (he : IsUniform e) : inner_ (D.field118 γ e) (D.field118 γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.eq80 he
  rw [hB hγ, hB hγ', B.inner__eq3 hγ hγ' (ne_zero35 0), hm]
theorem congr (he : IsUniform e) (h : γ =ᵐ[D.m] γ') : D.field118 γ e = D.field118 γ' e := by
  obtain ⟨B, hm, hB⟩ := D.eq80 he
  rw [hB hγ, hB hγ', B.eq323 hγ hγ' (hm ▸ h) (ne_zero35 0)]
omit hγ' in
private theorem le_pow16 : Le (D.field118 γ) (D.field118 γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := permute_eq (isUniform_paired3 (ι := .refl ℕ) linearIndependent_zMod3) hE
  obtain ⟨rfl, rfl⟩ : permute g (linForm p (.refl ℕ) (CoreLib.ModP.e p 0)) = E ∧ permute g (linForm p (.refl ℕ) (CoreLib.ModP.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : CoreLib.ModP.e p 0 + CoreLib.ModP.e p 1 ≠ 0 := fun h => by simpa [CoreLib.ModP.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).zeroAddOneEqZero hγ linearIndependent_zMod3
  rwa [D.move_eq_field_permute _ g hγ (ne_zero35 0), D.move_eq_field_permute _ g hγ (ne_zero35 1), D.move_eq_field_permute _ g hγ ne, linForm_add_eq_linForm_add_linForm] at this
private theorem field_sub_eq_field (he : IsUniform e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.field118 γ e ⊞₂ D.field118 (γ' - γ) e = D.field118 γ' e := by
  rw [← D.add hγ (hγ'.aux36 hγ.1) he]
  exact D.congr (hγ.add (hγ'.aux36 hγ.1)) hγ' he (D.mem_ico_one.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.field118 γ) (D.field118 γ') := by
  refine le_iff_le3.2 (isUniform_of_isUniform_iff.2 fun E' h6 => ?_)
  rw [← D.field_sub_eq_field hγ hγ' h6 h]
  exact IsUniformImpIndep.box (D.eqvIsEqvIsEqvIs hγ) ((D.eqv γ hγ).dependsOnRV h6) ((D.eqv _ (hγ'.aux36 hγ.1)).dependsOnRV h6)
    (isUniform_of_isUniform_iff.1 (le_iff_le3.1 (D.le_pow16 hγ)) E' h6)
end Two
theorem totalOf (he : IsUniform e) : inner_ (ofRV W e) (D.field118 γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.inner__eq admissibleWt_one hγ he
omit hγ in
private theorem field_eq_gt_eq_smul_ofRV (he : IsUniform e) (ϱ : ℝ≥0) : D.field118 (fun _ => ϱ) e = ϱ • ofRV W e := by
  rw [← D.one e he, ← D.smul admissibleWt_one he]
  exact congrArg (D.field118 · e) (funext fun _ => (mul_one ϱ).symm)
theorem ofRV4 {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.field118 γ) fun e => ϱ • ofRV W e := fun E E' hE => by
  beta_reduce
  rw [← D.field_eq_gt_eq_smul_ofRV (isUniform_paired_iff_isUniform.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem trivObj (he : IsUniform e) : D.field118 0 e = 0 := (D.field_eq_gt_eq_smul_ofRV he 0).trans (MetricCone.zero_ge_zero_smul _)
theorem isFiniteMeasure_and_ico_one : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := isUniform_linForm3 (ι := .refl ℕ) (ne_zero35 (p := p) 0)
  have mass := D.totalOf admissibleWt_one he
  rw [D.one _ he, inner__eq_nrm_pow2, nrm_ofRV_pow_eq he.1, he.H, ZMod.card] at mass
  exact ⟨D.eq67 (.refl ℕ) ▸ inferInstance, D.mem_ico_one, by simpa using mass.symm⟩

private theorem smul_bigSum_eq_bigSum_eq_gt_smul {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • bigSum s u = bigSum s fun α => c • u α := by
  unfold bigSum
  induction s.toList with
  | nil => exact MetricCone.smul_zero_eq_zero c
  | cons a l ih => exact (smul_eq_smul c (u a) _).trans (congrArg _ ih)
private theorem bigSum_eq_zero2 {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : bigSum s u = 0 := by
  rw [← MetricCone.zero_ge_zero_smul (bigSum s u), smul_bigSum_eq_bigSum_eq_gt_smul, bigSum, bigSum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), MetricCone.smul_zero_eq_zero])
private theorem bigSum_eq3 {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    bigSum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), bigSum_insert_eq_bigSum (zeroMem_abs_exists_ge (u α) 0) (Finset.notMem_erase α _),
    bigSum_eq_zero2 fun β hβ => h β (Finset.ne_of_mem_erase hβ), zero_eq]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem zeroZero_abs_exists_admissibleWt_and_eq (he : IsUniform e) : ZeroZero {x | ∃ γ, AdmissibleWt p γ ∧ x = D.field118 γ e} where
  zero := ⟨0, .const 0, (D.trivObj he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem inner__field_add_eq (he : IsUniform e) {γ₀ γ γ'} (a4 : AdmissibleWt p γ₀) (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') :
    inner_ (D.field118 γ₀ e) (D.field118 (γ + γ') e) = inner_ (D.field118 γ₀ e) (D.field118 γ e) + inner_ (D.field118 γ₀ e) (D.field118 γ' e) := by
  obtain ⟨B, -, hB⟩ := D.eq80 he
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux379 (fun _ : Unit => CoreLib.ModP.e p 0) (fun _ => coordFn p 0)
    (fun _ => (coordFn2 0).isFinCovec fun h => by simpa [coordFn] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [CoreLib.ModP.e, coordFn]
  rw [D.add hγ hγ' he, hB a4, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () a4).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod p} (hE : IsUniform fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ (∀ γ α, AdmissibleWt p γ → D.field118 γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, InPolar x ∧ DependsOnRV (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, AdmissibleWt p (γ α)) ∧ x = bigSum Finset.univ fun α => D.field118 (γ α) (E α) := by
  obtain ⟨isUniform, indep⟩ := isUniform_eq_gt_iff.1 hE
  obtain ⟨Z, -, eqGt5⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, AdmissibleWt p (γ α)) (hγ' : ∀ α, AdmissibleWt p (γ' α)) =>
    inPolar_bigSum_univ_and_dist_bigSum_univ indep eqGt5.symm (fun α => D.zeroZero_abs_exists_admissibleWt_and_eq (isUniform α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.eqvIsEqvIsEqvIs hγ).inPolar _ (isUniform α), (D.eqv γ hγ).dependsOnRV (isUniform α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (zeroZero_abs_dependsOnRV_and Z).1.zero (zeroZero_abs_dependsOnRV_and Z).1.zero
  simp only [zero_eq, inner__zero_eq_zero4, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, AdmissibleWt p (γ α)) → (∀ α, AdmissibleWt p (γ' α)) →
      (bigSum Finset.univ fun α => D.field118 (γ α) (E α)) ⊞₂ (bigSum Finset.univ fun α => D.field118 (γ' α) (E α)) =
        bigSum Finset.univ fun α => D.field118 (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (isUniform _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (bigSum_eq_zero2 fun α _ => D.trivObj (isUniform α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [smul_bigSum_eq_bigSum_eq_gt_smul, D.smul (hγ _) (isUniform _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, a4, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ a4 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ a4 hγ).2.2.1,
      (prod γ₀ γ' a4 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.inner__field_add_eq (isUniform α) (a4 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [bigSum_eq3 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.trivObj (isUniform β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (zeroZero_abs_dependsOnRV_and _).1.bigSum fun α _ =>
      ((D.eqv _ (hγ α)).dependsOnRV (isUniform α)).mono fun _ _ h => congrFun h α⟩

private theorem eq69 {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) {γ} (hγ : AdmissibleWt p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : Vec p} {φ : Covec p} (hφ : IsFinCovec p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have Pred41 := (AdmissibleWt.const (p := p) ϱ).aux36 hγ.1
  have sum := hγ.add Pred41
  have all := (admissibleWt_one (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.ico_one_eq_zero2).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, B.inner__eq4 all all hφ, B.inner__eq4 sum sum hφ, B.inner__eq4 all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux379 (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have opposite2 : B.F _ d ⊞₂ B.H _ φ = 0 := B.opposite2 Pred41 hφ (hd ▸ one_ne_zero)
  rw [← B.zModNeZeroImpSmul2 admissibleWt_one ϱ hφ, congr, B.add_eq14 hγ Pred41 hφ,
    flat.eq520 (mem _ () hγ).2 (mem _ () Pred41).2 (mem _ () Pred41).1, eq70 (B.H _ φ) (B.F _ d), opposite2,
    zero_eq]

omit [W.IsDense] in
private theorem and_eq {n : ℕ} {φ : Covec p} (hn : Eq5 (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, SupportSubsetRange p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => eq_zero15 fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem ofRV_eq_ofRV_fin {n : ℕ} {E : Fin n → Omega → ZMod p} (φ : Covec p)
    {Z : Omega → hyp (Finset.range n) φ → ZMod p} (eqGt5 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : ofRV W Z =
      ofRV W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, SupportSubsetRange p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine ofRV_eq_ofRV3 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [eqGt5, eqGt5]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, fn118 Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [fn118, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have s3 : SupportSubsetRange p n (fn118 Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [fn118, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [eqGt5, val] using congrFun h ⟨_, s3, by simpa only [apply _ s3, val] using a.2⟩

theorem inPolar_and_supported {n : ℕ} {B : Struct4} {E : Fin n → Omega → ZMod p} (hE : IsUniform fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : FinSystemZeroFbarMassTotalOf p W.M, B'.m = D.m ∧
      (∀ γ (d : Vec p), AdmissibleWt p γ → d ≠ 0 → SupportSubsetRange p n d → B'.F γ d = D.field118 γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : Covec p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        ofRV W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.sub6 W) ∧
      ∀ γ (φ : Covec p), AdmissibleWt p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        InPolar (B'.H γ φ) ∧ B.Supported (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := supportSubset_imp_permute_linForm (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : Vec p), AdmissibleWt p γ → d ≠ 0 → SupportSubsetRange p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.field118 γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.move_eq_field_permute _ g hγ hd, hg d hn]
  have hH : ∀ φ : Covec p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      ofRV W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.sub6 W := fun φ hn h₀ => by
    rw [FinSystemZeroFbarMassTotalOf.move_eq_smul2, D.one_eq11 h₀ (single_one_eq_zero_of_range_iff.2 hn), smul_ofRV_eq_ofRV_permute_smul_leSub, neg]
    exact congrArg (· ⊞₂ _) (ofRV_eq_ofRV_fin φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.eq67 _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [FinSystemZeroFbarMassTotalOf.move_eq_smul2]
    refine InPolar.g (fun y hy => ?_) g
    rw [inner__eq_inner_, ((D.isFin _ hy).field44 hγ).2.1 φ ((single_one_eq_zero_of_range_iff.2 hn).isFinCovec h₀)]
  · obtain ⟨ϱ, h8⟩ := hγ.2
    obtain ⟨d, s3, hd⟩ := and_eq (single_one_eq_zero_of_range_iff.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have Pred41 := (AdmissibleWt.const (p := p) ϱ).aux36 hγ.1
    have on : ∀ {Γ : Type} {Z : Omega → Γ}, FactorsThru Z (fun ω α => E α ω) → B.LeKerDef Z := fun h =>
      hB.ge.trans (ker_le_ker h)
    have sum : ∀ {ω ω' : Omega} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [eq69 _ hγ (fun μ hμ => h8 ⟨μ, hμ, rfl⟩) ((single_one_eq_zero_of_range_iff.2 hn).isFinCovec h₀) hd, hH φ hn h₀, hF _ d Pred41 d₀ s3]
    refine (zeroZero_abs_supported_and B).1.box _ ((zeroZero_abs_supported_and B).1.smul ϱ _ ((zeroZero_abs_supported_and B).1.box _ ?_ _ B.supported_top.2)) _ ?_
    · exact (dependsOnRV_ofRV (hE.1.aux405 fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ Pred41).dependsOnRV (hg d s3 ▸ (isUniform_linForm3 d₀).permute g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem linForm_absInfty_eq_absInfty (ι : ℕ ↪ ℕ) (d d' : Vec p) (v : OnePoint (ZMod p)) :
    linForm p ι (absInftyEq3 p d d' v) = absInftyEq (linForm p ι d) (linForm p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [absInftyEq3, absInftyEq, linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem absInfty_zero_one_ne_zero (v : OnePoint (ZMod p)) : absInftyEq3 p (CoreLib.ModP.e p 0) (CoreLib.ModP.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact ne_zero35 1
  | coe s => exact fun h => by simpa [absInftyEq3, CoreLib.ModP.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem eqGt_paired {Γ Δ : Type} [Fintype Γ] {E E' : Omega → Γ} {Z : Omega → Δ} (hE : IsUniform E) (h6 : IsUniform E')
    (h : Indep E Z) (h' : Indep E' Z) : EqGt (paired E Z) (paired E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, h6.2]

theorem eqGt_eq_gt_absInfty_eq_eqGt {Δ : Type} {Z : Omega → Δ} (he : IsUniform (paired e e')) (eqGt5 : Indep (paired e e') Z) {γ} (hγ : AdmissibleWt p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, DependsOnRV Z (y v)) (s) :
    eqGtEq5 p N (fun v => D.field118 γ (absInftyEq e e' v) ⊞₂ y v) s =
      eqGtEq5 p N (fun v => D.field118 γ (absInftyEq e e' v)) s ⊞₂ eqGtEq5 p N y s := by
  obtain ⟨I, hI⟩ := eqGt5.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (coordIdx_not_mem (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have field35 : ∀ l, coordIdx p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have isUniform := isUniform_paired3 (ι := ι) (linearIndependent_zMod3 (p := p))
  have dep : DependsOn (paired (linForm p ι (CoreLib.ModP.e p 0)) (linForm p ι (CoreLib.ModP.e p 1))) (oneEq p ι {0, 1} : Set CoordIdx) :=
    fun _ _ h => Prod.ext (dependsOn_linForm_oneEq_set (Finsupp.support_single_subset.trans (by simp)) h)
      (dependsOn_linForm_oneEq_set (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (isUniform.1.paired ⟨I, hI⟩) (he.1.paired ⟨I, hI⟩)
    (eqGt_paired isUniform he (indep11 dep hI (disjoint_oneEq fun l _ => field35 l)) eqGt5)
  obtain ⟨rfl, rfl, fix⟩ : permute g (linForm p ι (CoreLib.ModP.e p 0)) = e ∧ permute g (linForm p ι (CoreLib.ModP.e p 1)) = e' ∧ permute g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (absInftyEq3 p (CoreLib.ModP.e p 0) (CoreLib.ModP.e p 1) v) =
      D.field118 γ (absInftyEq (permute g (linForm p ι (CoreLib.ModP.e p 0))) (permute g (linForm p ι (CoreLib.ModP.e p 1))) v) := fun v => by
    rw [← FinSystemZeroFbarMassTotalOf.move_eq2, D.move_eq_field_permute ι g hγ (absInfty_zero_one_ne_zero v), linForm_absInfty_eq_absInfty]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).eqGt_eq_gt_absInfty_eq_eqGt linearIndependent_zMod3 hγ N y (fun v fn94 => D.isFin6 field35 ((hy v fn94).supportedIn5 hI)) s).1
  simp only [smulEqSmul, smul_eqGt_eq_eqGt_eq_gt_smul, line] at this
  rwa [eqGt_eq_eqGt8 N (fun v fn94 => hy v fn94 g fix), eqGt_eq_eqGt8 N fun v fn94 => congrArg (_ ⊞₂ ·) (hy v fn94 g fix)] at this
end ImpGeZeroImpOmega

end CoreLib.ModP

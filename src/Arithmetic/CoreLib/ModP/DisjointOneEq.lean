module

public import Arithmetic.CoreLib.ModP.IsFinCovec

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
namespace NSEq16
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {ι ι' : ℕ ↪ ℕ}

theorem linForm_eq_sum {n : ℕ} {d : Vec p} (hd : SupportSubsetRange p n d) :
    linForm p ι d = fun ω => ∑ α : Fin n, d α * coordOf p (ι α) ω := funext fun ω => by
  rw [linForm, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem supportSubset (d : Vec p) : ∀ᶠ n in atTop, SupportSubsetRange p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem disjoint_oneEq {s : Finset ℕ} {I : Finset CoordIdx} (h : ∀ l ∈ s, coordIdx p (ι l) ∉ I) :
    Disjoint (oneEq p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem coordIdx_not_mem (ι : ℕ ↪ ℕ) (I : Finset CoordIdx) : ∀ᶠ l in atTop, coordIdx p (ι l) ∉ I := by
  have inj : Function.Injective fun l => coordIdx p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem supportSubset_imp_permute_linForm (ι : ℕ ↪ ℕ) {n : ℕ} {B : Struct4} {E : Fin n → Omega → ZMod p} (hE : IsUniform fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : Ren,
      (∀ d, SupportSubsetRange p n d → permute g (linForm p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • leSubTopDef W (oneEq p ι (Finset.range n)) = B.sub6 W := by
  obtain ⟨g, hg, moveOneOffPart⟩ := Struct4.coordOf_eq_and_eq le202 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [linForm_eq_sum hd, ← hg]
    rfl
  · rw [← Struct4.sub_eq_sub9 moveOneOffPart, Struct4.sub6]
    congr 2
    ext m
    simp [oneEq, Fin.exists_iff]

theorem one_zero_eq {d : Vec p} (hd : d ≠ 0) : ∃ g : GLfin p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : Covec p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨coordFn p 0 + coordFn p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, coordFn, this],
        by simpa [coordFn, h] using hl⟩
      simp [e, coordFn, hn.ne, hn.ne_zero.symm]
    · exact ⟨coordFn p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, coordFn, hn.ne], by simp [e, coordFn], h⟩
  let f : Vec p →ₗ[ZMod p] Vec p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : Vec p →ₗ[ZMod p] Vec p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

theorem admissibleWt_one : AdmissibleWt p 1 := AdmissibleWt.const 1

variable [W.IsDense]
def aux39 (W : ModPSystem p) [W.IsDense] (ι : ℕ ↪ ℕ) : FinSystemZeroFbarMassTotalOf p W.M where
  M₀ := W.M
  mass := W.mass
  a := actOn W ι
  X := fn279 W ι
  B := (aux204 W.mass (fn279 W ι)).some
  φ := LatticeSystem.Hom.fn177 _
  dimOf _ _ _ := rfl
theorem aux_one_eq_ofRV_linForm {d : Vec p} (hd : d ≠ 0) : (aux39 W ι).F 1 d = ofRV W (linForm p ι d) := (aux39 W ι).one_eq16 hd
theorem aux_one_eq_ofRV {φ : Covec p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : Eq5 s φ) :
    (aux39 W ι).H 1 φ = ofRVTheoremCovec W ι s φ := ((aux39 W ι).one_eq11 (hs.isFinCovec h₀)).trans (rangeS_eq_ofRV hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ)
include hγ
theorem eqGt_smul_aux_eq (g : GLfin p) {d : Vec p} (hd : d ≠ 0) : eq_gt_eq_gt2 ι g • (aux39 W ι).F γ d = (aux39 W ι).F γ (g.1 d) := by
  rw [FinSystemZeroFbarMassTotalOf.F, FinSystemZeroFbarMassTotalOf.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((aux39 W ι).B.field44 ⟨γ, hγ⟩).gLfinNeZeroImpUnit g d hd

theorem dependsOnRV_linForm_aux {d₀ : Vec p} (h₀ : d₀ ≠ 0) : DependsOnRV (linForm p ι d₀) ((aux39 W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, field35⟩ :=
    ((supportSubset d₀).and (eventually_forall_ge_atTop.2 (coordIdx_not_mem (p := p) ι I))).exists
  refine (aux39 W ι).mem43 (coneClosed_abs_mem_smul {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ x2 => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : permute g (linForm p ι d) = linForm p ι d :=
      Renaming.permute_eq4 hI (disjoint_oneEq fun l mem => field35 l (hl l mem)).symm (dependsOn_linForm_oneEq_set subset_rfl)
    rw [aux_one_eq_ofRV_linForm ne]
    refine dependsOnRV_ofRV (loc_linForm _) g (funext fun ω => ?_)
    simp only [linForm_add_eq_linForm_add_linForm, linForm_smul_eq_gt]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (range2 hφ).exists
    have aux241 : Eq5 (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (x2 l) fun h => hn l (by simpa [h] using hl)
    rw [aux_one_eq_ofRV hφ.1 aux241]
    exact supportedIn_oneEq_ofRV _ φ g I hI (disjoint_oneEq fun l hl => field35 l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem tendsto_eq_gt15 (W : ModPSystem p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → Ren,
    (∀ d, ∀ᶠ n in atTop, permute (g n) (linForm p ι d) = linForm p ι' d) ∧ ∀ γ, AdmissibleWt p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (aux39 W ι).F γ d) atTop (𝓝 ((aux39 W ι').F γ d)) := by
  choose g hg neg using fun n =>
    supportSubset_imp_permute_linForm (W := W) ι (isUniform_eq_gt_coordOf2 le202 (Fin.valEmbedding.trans ι')) (oneEq_rangeImage_fin_eq ι' (le202 (p := p)) n)
  have carry : ∀ n d, SupportSubsetRange p n d → permute (g n) (linForm p ι d) = linForm p ι' d := fun n d hd =>
    (hg n d hd).trans (linForm_eq_sum hd).symm
  refine ⟨g, fun d => (supportSubset d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((aux39 W ι).mem59 (aux39 W ι') (zeroMem_abs_tendsto_eq g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, SupportSubsetRange])
    refine tendsto_const_nhds.congr' ((supportSubset d).mono fun n hn => ?_)
    exact (aux_one_eq_ofRV_linForm h₀).trans (by simp only [aux_one_eq_ofRV_linForm h₀, smul_ofRV_eq_ofRV _ (loc_linForm d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((range2 hφ).mono fun n hn => ?_)
    refine (aux_one_eq_ofRV hφ.1 hn).trans ?_
    have : permute (g n) (fn90 ι (hyp (Finset.range n) φ)) = fn90 ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [aux_one_eq_ofRV hφ.1 hn, smul_ofRV_eq_ofRV_permute_smul_leSub, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem aux_eq_aux3 (W : ModPSystem p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (aux39 W ι).m = (aux39 W ι').m := by
  obtain ⟨g, -, lim⟩ := tendsto_eq_gt15 W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have field44 := (admissibleWt_one (p := p)).indicator2 hI
  have statement_eq := (continuous_eq_gt_inner__one.tendsto _).comp ((lim _ field44 _ h₀).prodMk_nhds (lim 1 admissibleWt_one _ h₀))
  have mass : ∀ ι, inner_ ((aux39 W ι).F (I.indicator 1) (e p 0)) ((aux39 W ι).F 1 (e p 0)) = (aux39 W ι).m.real I :=
    fun ι => by
      rw [FinSystemZeroFbarMassTotalOf.inner__eq3 _ field44 admissibleWt_one h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, inner_SmulEqInner_, mass] at statement_eq
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds statement_eq)

theorem aux_eq_existsRen_linForm (ι ι' : ℕ ↪ ℕ) {d : Vec p} (hd : d ≠ 0) :
    (aux39 W ι').F γ d = existsRenPermute (linForm p ι (e p 0)) ((aux39 W ι).F γ (e p 0)) (linForm p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := dependsOnRV_linForm_aux (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := one_zero_eq hd
  obtain ⟨g, carry, lim⟩ := tendsto_eq_gt15 W ι ι'
  rw [← eqGt_smul_aux_eq hγ h h₀, ← permute_eqGt_linForm_eq, ← (eqv_existsRen_and_existsRen (isUniform_linForm3 h₀) fix).1 _ _ (isUniform_linForm3 h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, existsRen_permute_eq_smul fix]
end NSEq16

end CoreLib.ModP

module

public import Arithmetic.CoreLib.ModP.CondProjSmulEqGtEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeDecidableEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n : ℕ}

def ofBijectiveTheoremLt (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit n)
theorem pDigit_symm_eq {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : pDigit p i ((ofBijectiveTheoremLt p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((ofBijectiveTheoremLt p n).apply_symm_apply v) ⟨i, hi⟩
def ofBijectiveSymmComp (D : ImpGeZeroImpOmega W) (γ : ℕ → ℝ → ℝ≥0) (E : Omega → Fin n → ZMod p) : W.M.F := fn244 D n γ ((ofBijectiveTheoremLt p n).symm ∘ E)

variable [W.IsDense] (D : ImpGeZeroImpOmega W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) (hγ' : ∀ i, AdmissibleWt p (γ' i))
  {E E' : Omega → Fin n → ZMod p}
omit [W.IsDense] in
theorem ofBijective_eq_bigSum_range {E : Omega → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.field118 (γ i) (fun ω => E ω i) = u i) : ofBijectiveSymmComp D γ E = bigSum (Finset.range n) u :=
  bigSum_eq_bigSum4 fun i hi => (congrArg _ (funext fun ω => pDigit_symm_eq (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem ofBijective_eq_gt_one (hE : IsUniform E) : ofBijectiveSymmComp D (fun _ => 1) E = ofRV W E :=
  (eq_gt_one_eq_ofRV (isUniform17 hE _)).trans
    (ofRV_eq_ofRV3 (fun _ _ e => congrArg (ofBijectiveTheoremLt p n).symm e) fun _ _ e => (ofBijectiveTheoremLt p n).symm.injective e)
theorem ofBijective_mem (hE : IsUniform E) : ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, AdmissibleWt p (γ i)) → ofBijectiveSymmComp D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (zeroZero flat).bigSum fun i hi => ?_⟩
  exact (congrArg (D.field118 (γ i)) (funext fun ω => pDigit_symm_eq (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem eqvIs_ofBijective_eq : EqvIsUniformImp (ofBijectiveSymmComp (n := n) D γ) :=
  ⟨(eqvIs4 hγ).eqv.comp (cardDiv _), fun _ hE => (eqvIs4 hγ).inPolar _ (isUniform17 hE _)⟩
theorem ofBijective_eq_gt_sub (hE : IsUniform E) : ofBijectiveSymmComp D γ (fun ω => -E ω) = ofBijectiveSymmComp D γ E := by
  refine ofBijective_eq_bigSum_range D fun i => ?_
  have := D.twistBy (hγ i) ((isUniform_eq_gt_iff (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (pDigit_symm_eq i.2 (E ω)).symm))
include hγ'
theorem ofBijective_add_eq_ofBijective (hE : IsUniform E) : ofBijectiveSymmComp D (γ + γ') E = ofBijectiveSymmComp D γ E ⊞₂ ofBijectiveSymmComp D γ' E :=
  (add_eq_and_smul hγ hγ' 1 (isUniform17 hE _)).1
theorem ofBijective_eq_bigSum_range_eq_gt_field (hE : IsUniform (paired E E')) : ofBijectiveSymmComp D γ E ⊞₂ ofBijectiveSymmComp D γ' E' = bigSum (Finset.range n) fun i =>
    D.field118 (γ i) (pDigit p i ∘ (ofBijectiveTheoremLt p n).symm ∘ E) ⊞₂ D.field118 (γ' i) (pDigit p i ∘ (ofBijectiveTheoremLt p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (isUniform17 hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine bigSum_eq_bigSum_eq_gt flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.field118 (γ i)) (funext fun ω => pDigit_symm_eq (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.field118 (γ' i)) (funext fun ω => pDigit_symm_eq (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem ofBijective_eq_ofBijective (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (ofBijectiveSymmComp (n := n) D γ) (ofBijectiveSymmComp D γ') := fun E E' hE => by
  rw [ofBijective_eq_bigSum_range_eq_gt_field D hγ hγ' hE, ofBijective_eq_bigSum_range_eq_gt_field D hγ hγ' (isUniform_paired4 (isUniform_paired_eq_gt_add hE))]
  refine bigSum_eq_bigSum4 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, pDigit_symm_eq hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (isUniform_paired_iff_isUniform.2 ⟨?_, ?_, ?_⟩)
  · exact ((isUniform_eq_gt_iff (E := fun α ω => E ω α)).1 (isUniform19 hE)).1 _
  · exact ((isUniform_eq_gt_iff (E := fun α ω => E' ω α)).1 (isUniform18 hE)).1 _
  · exact (indep12 hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem condProj_ofBijective_eq_gt {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h6 : ∀ i μ, γ i μ ≤ ϱ) (hE : IsUniform (paired E E')) :
    condProj E (ofBijectiveSymmComp D γ E' ⊞₂ ofBijectiveSymmComp D γ' fun ω => E ω + E' ω) = ofBijectiveSymmComp D (γ' ⊓ γ) E := by
  have eq31 : ∀ i, AdmissibleWt p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, AdmissibleWt p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).aux36 (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, AdmissibleWt p ((γ' - γ) i) := fun i => (hγ' i).aux36 (hγ i).1
  have pc : ∀ i, AdmissibleWt p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (AdmissibleWt.const 1).aux36 (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (h6 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have mul8 : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : Omega → Fin n → ZMod p, IsUniform E →
      ofBijectiveSymmComp D (ϱ⁻¹ • (γ - γ')) E ⊞₂ ofBijectiveSymmComp D (1 - ϱ⁻¹ • (γ - γ')) E = ofRV W E := fun E hE => by
    rw [← ofBijective_add_eq_ofBijective D pa pc hE, ac, ofBijective_eq_gt_one D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, AdmissibleWt p (δ i)) → ∀ E : Omega → Fin n → ZMod p, IsUniform E →
      inner_ (ofBijectiveSymmComp D δ E) (ofRV W E) = inner_ (ofBijectiveSymmComp D δ E) (ofBijectiveSymmComp D (ϱ⁻¹ • (γ - γ')) E) +
        inner_ (ofBijectiveSymmComp D δ E) (ofBijectiveSymmComp D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := ofBijective_mem D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : Omega → Fin n → ZMod p, IsUniform E → ofBijectiveSymmComp D (γ' ⊓ γ) E ⊞₂ ofBijectiveSymmComp D (γ' - γ) E = ofBijectiveSymmComp D γ' E := fun E hE => by
    rw [← ofBijective_add_eq_ofBijective D eq31 pb hE, mul8]
  have := condProj_smul_eq_gt_eq_gt (eqvIs_ofBijective_eq D pa) (eqvIs_ofBijective_eq D pc) (eqvIs_ofBijective_eq D eq31) (eqvIs_ofBijective_eq D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.permute g), (eqvIs_ofBijective_eq D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (eqvIs_ofBijective_eq D hγ').inPolar E hE⟩
    (ofBijective_eq_ofBijective D pc pc fun _ _ => le_rfl) (ofBijective_eq_ofBijective D eq31 eq31 fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (isUniform18 hE)]
      exact ofBijective_eq_ofBijective D eq31 hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => ofBijective_eq_gt_sub D eq31 hE) compl (fun E hE => (add _ eq31 E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (isUniform18 (isUniform_paired_eq_gt_add2 hE)), ofBijectiveSymmComp, ofBijectiveSymmComp, ← (add_eq_and_smul pa pa ϱ (isUniform17 (isUniform18 hE) _)).2.1,
      ← (add_eq_and_smul (γ' := ϱ • ϱ⁻¹ • (γ - γ')) eq31 (fun i => (pa i).smul ϱ) 1 (isUniform17 (isUniform18 hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, ofBijectiveSymmComp, ofBijectiveSymmComp, (add_eq_and_smul pb pa 1 (isUniform17 hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end CoreLib.ModP.NSFintypeDecidableEq

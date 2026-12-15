module

public import Arithmetic.CoreLib.ModP.FlatZeroMemAdmissibleWt
public import Arithmetic.CoreLib.ModP.IffTendstoGeZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section Products
variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, Omega → Γ α} {x y V : σ → W.M.F}
theorem bigSum_univ_smul_bigSum (h : LocAndPrOf Z) (hx : ∀ α, InPolar (x α) ∧ DependsOnRV (Z α) (x α)) (hV : ∀ α, InPolar (V α) ∧ DependsOnRV (Z α) (V α))
    (hs : ∀ α, InPolar (x α ⊞₂ V α)) (t : ℝ≥0) :
    bigSum Finset.univ x ⊞₂ t • bigSum Finset.univ V = bigSum Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit (Loc.piProd h.1)
  rw [smul_bigSum_eq_bigSum_eq_gt_smul]
  refine (inPolar_bigSum_univ_and_dist_bigSum_univ h ind.symm (fun α => (zeroMem_abs_exists_ge (x α) (V α)).zeroZero2) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (zeroZero_abs_dependsOnRV_and Z').1.zero (zeroZero_abs_dependsOnRV_and Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨inPolar_smul (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.inner__eq_zero3 ((hx α).2.existsSupported (h.1 α)) hu,
      (hV α).1.inner__eq_zero3 ((hV α).2.existsSupported (h.1 α)) hu⟩) a b,
    (zeroZero_abs_dependsOnRV_and _).1.box _ ((zeroZero_abs_dependsOnRV_and _).1.smul a _ (hx α).2) _ ((zeroZero_abs_dependsOnRV_and _).1.smul b _ (hV α).2)⟩

theorem bigSum_univ_bigSum_univ (h : LocAndPrOf Z) (hx : ∀ α, InPolar (x α) ∧ DependsOnRV (Z α) (x α)) (hy : ∀ α, InPolar (y α) ∧ DependsOnRV (Z α) (y α))
    (hV : ∀ α, InPolar (V α) ∧ DependsOnRV (Z α) (V α)) (h6 : ∀ α, InPolar (x α ⊞₂ V α)) (h8 : ∀ α, InPolar (y α ⊞₂ V α))
    (imp2 : ∀ α, Eq7 (V α) (x α) (y α)) : Eq7 (bigSum Finset.univ V) (bigSum Finset.univ x) (bigSum Finset.univ y) := by
  refine iff_tendsto_ge_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => iff_tendsto_ge_zero.1 (imp2 α)))
  rw [bigSum_univ_smul_bigSum h hx hV h6, bigSum_univ_smul_bigSum h hy hV h8]
  exact dist_bigSum_le_sum_mem_dist _ _ _

theorem iInf_eq_iInf7 {Δ Θ : Type} {Y : Omega → Δ} {Y' : Omega → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : InPolar V)
    (hV : DependsOnRV Y V) (h6 : DependsOnRV Y' Ξ) (hx : DependsOnRV Y' x) (hy : DependsOnRV Y' y) : iInfGeZero (V ⊞₂ Ξ) x y = iInfGeZero Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (zeroZero_abs_dependsOnRV_and Y).1.smul t _ hV
  have h6 := (zeroZero_abs_dependsOnRV_and Y').1.smul t _ h6
  have split : ∀ z : W.M.F, DependsOnRV Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_eq_smul, eq70 z, eq70 z, (dist_eq_dist_and_eq h hN hV h6 hz).2]
  rw [split x hx, split y hy, (dist_eq_dist_and_eq h hN hV ((zeroZero_abs_dependsOnRV_and Y').1.box _ hx _ h6) ((zeroZero_abs_dependsOnRV_and Y').1.box _ hy _ h6)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem inPolar_bigSum_and_dependsOnRV {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : InPolar (bigSumRangeEq2 W n E) ∧ DependsOnRV E (bigSumRangeEq2 W n E) := by
  obtain ⟨E', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  obtain ⟨D⟩ := aux457 (W := W)
  exact (pred_bigSum_of_opposite_bigSum (D := D) hE hB).2.1

theorem iInf_bigSum_eq_iInf {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : DependsOnRV (fun ω β => E (i β) ω) x) (hy : DependsOnRV (fun ω β => E (i β) ω) y) :
    iInfGeZero (bigSumUnivEq W n E) x y = iInfGeZero (bigSumUnivEq W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := aux457 (W := W)
  obtain ⟨𝒦, h⟩ := flatZero D hE
  have fn165 := fun α => inPolar_bigSum_and_dependsOnRV (W := W) ((isUniform_eq_gt_iff.1 hE).1 α)
  have split : bigSumUnivEq W n E = (bigSum (Finset.univ.map i)ᶜ fun α => bigSumRangeEq2 W n (E α)) ⊞₂ bigSumUnivEq W n (E ∘ i) := by
    rw [bigSumUnivEq, bigSumUnivEq, ← Finset.union_compl (Finset.univ.map i), h.flat.bigSum_union_eq_bigSum disjoint_compl_right fun α _ => h.fn165 α,
      h.flat.bigSum_map_eq_bigSum_eq_gt i fun β _ => h.fn165 _, eq70]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    indep5 hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact iInf_eq_iInf7 ind (h.inPolar _ (h.flat.bigSum_mem fun α _ => h.fn165 α))
    ((zeroZero_abs_dependsOnRV_and _).1.bigSum fun α hα => (fn165 α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((zeroZero_abs_dependsOnRV_and _).1.bigSum fun β _ => (fn165 (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem elimEqGtInlElim {E L : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω) (hL : LeTruncModEq E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, AdmissibleWt p (γ α i)) (t : ℝ≥0) :
    (bigSum Finset.univ fun α => fn244 D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • bigSumUnivEq W n E =
      bigSum Finset.univ fun α => bigSum (Finset.range n) fun i =>
        D.field118 (γ α i) (pDigit p i ∘ L α) ⊞₂ t • ofRV W (truncModAbbrevImp i E) := by
  obtain ⟨𝒦, h⟩ := flatZero D (hL.isUniform hE)
  have low : ∀ i ∈ Finset.range n, t • ofRV W (truncModAbbrevImp i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.ofRV_truncMod_eq_ofRV (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← bigSum_eq_gt_eq_card_ge_zero, bigSum_eq_bigSum_range hE, smul_bigSum_eq_bigSum_eq_gt_smul,
    ← h.flat.bigSum_eq_bigSum_eq_gt (fun α _ => h.fn244 (hγ α) α) fun _ _ => h.flat.bigSum_mem low]
  exact bigSum_eq_bigSum4 fun α _ => (h.flat.bigSum_eq_bigSum_eq_gt (fun i hi => h.field118 (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem bigSum_add_one_bigSum_univ_eq_gt {E : σ → Omega → ZMod (p ^ (n + 1))} (hE : IsUniform fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, AdmissibleWt p (γ α i)) :
    Eq7 (bigSumUnivEq W (n + 1) E) (bigSum Finset.univ fun α => fn244 D (n + 1) (γ α) (mulSum (g α) E))
      (bigSum Finset.univ fun α => fn244 D (n + 1) (γ α) (ofBijectiveSymmFin (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have statement_eq := leTrunc_eq_gt_ofBijective E hg
  refine aux449 (t := Fintype.card σ * t) ?_
  rw [elimEqGtInlElim hE (leTrunc_eq_gt_mulSum E hg) hγ, elimEqGtInlElim hE statement_eq hγ]
  refine bigSum_eq_bigSum4 fun α _ => bigSum_eq_bigSum4 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := zMod_pow_add_one_of_exists_imp hi (g α)
  have ind : Indep (pDigit p i ∘ ofBijectiveSymmFin (g α) E) (truncModAbbrevImp i E) := (indep_truncMod_pDigit (statement_eq.isUniform hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((statement_eq i hi.le ω ω').2 (congrFun e))
  rw [← eq_gt_add_smul (D.eqv _ (hγ α i)) (D.ofRV4 (hγ α i) (ht α i hi))
    ((isUniform_eq_gt_iff.1 (isUniform_fin_eq_gt_pDigit_comp (statement_eq.isUniform hE))).1 (α, ⟨i, hi⟩)) ind κ, pDigit_comp_ofBijective_eq _ _ hi]
  exact congrArg (fun e => D.field118 (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem bigSum_add_one_bigSum_univ_bigSum_univ {E : σ → Omega → ZMod (p ^ (n + 1))} (hE : IsUniform fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, AdmissibleWt p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, DependsOnRV (mulSum (g α) E) (x α))
    (h : ∀ α, Eq7 (bigSumRangeEq2 W (n + 1) (mulSum (g α) E)) (x α) (fn244 D (n + 1) (γ α) (mulSum (g α) E))) (hp : 3 ≤ p) :
    Eq7 (bigSumUnivEq W (n + 1) E) (bigSum Finset.univ x)
      (bigSum Finset.univ fun α => fn244 D (n + 1) (γ α) (ofBijectiveSymmFin (g α) E)) := by
  obtain ⟨isUniform, ind⟩ := isUniform_eq_gt_iff.1 ((leTrunc_eq_gt_mulSum E hg).isUniform hE)
  have x2 := fun α => ((h α).pDigit (isUniform α) hp (hγ α)).1
  have ny := fun α => ((Eq7.aux37 _ (fn244 D (n + 1) (γ α) (mulSum (g α) E))).pDigit (isUniform α) hp (hγ α)).1
  have := bigSum_univ_bigSum_univ ind (fun α => ⟨by simpa using x2 α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (eqvIs4 (hγ α)).eqv.dependsOnRV (isUniform α)⟩) (fun α => inPolar_bigSum_and_dependsOnRV (isUniform α))
    (fun α => by simpa using x2 α 1) (fun α => by simpa using ny α 1) h
  refine Eq7.trans ?_ (bigSum_add_one_bigSum_univ_eq_gt hE hg hγ)
  rwa [← (leTrunc_eq_gt_mulSum E hg).fn28 hE]

end CoreLib.ModP

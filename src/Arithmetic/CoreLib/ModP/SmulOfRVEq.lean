module

public import Arithmetic.CoreLib.ModP.OfBijectiveTheoremLt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeDecidableEq
open MetricCone Convexity

section Seq
variable {Γ : Type} [Fintype Γ]
def FintypeDecidableEqIsUniform (E : ℕ → Omega → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), IsUniform fun ω α => E (i α) ω
variable {E : ℕ → Omega → Γ} (hE : FintypeDecidableEqIsUniform E)
include hE
theorem FintypeDecidableEqIsUniform.paired {a b : ℕ} (h : a ≠ b) : IsUniform (paired (E a) (E b)) :=
  isUniform17 (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem FintypeDecidableEqIsUniform.keepPermute_zero_eq : ∃ g, KeepPermuteEq (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    permute_eq5 (hE.paired (a := 0) (b := 1) (by simp)) (hE.paired (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indep6 (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section Sec75
variable {K : Type} [Field K] {W : FieldSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem FintypeDecidableEqIsUniform.tendsto_inclOf_eq_gt {E : ℕ → Omega → Γ} (hE : FintypeDecidableEqIsUniform E) {z : (Omega → Γ) → (Omega → Γ) → W.M.F}
    (hz : ∀ (g : Ren) L L', IsUniform (ModP.paired L L') → g • z L L' = z (permute g L) (permute g L')) :
    Tendsto (inclOf fun i => z (E 0) (E (i + 1))) atTop (𝓝 (condProj (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.keepPermute_zero_eq
  have h6 := hE.paired (a := 0) (b := 1) (by simp)
  have fix : DependsOnRV (ModP.paired (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ h6, show permute g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show permute g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (zero_lt_imp_dist hg fix).2
  simp only [hz _ _ _ h6, hg.keep] at this
  exact this.congr fun N => inclOf_eq_inclOf fun i _ => congrArg _ (hg.move i)
def smulOfRVEq (c : ℝ≥0) (y : (Omega → Γ) → W.M.F) (L L' : Omega → Γ) : W.M.F := y L' ⊞₂ c • ofRV W fun ω => L ω + L' ω
theorem smul_smulOf_eq_smulOf {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : Ren) (L L' : Omega → Γ) (h : IsUniform (paired L L')) :
    g • smulOfRVEq c y L L' = smulOfRVEq c y (permute g L) (permute g L') := by
  rw [smulOfRVEq, smulEqSmul, smul_comm, hy g _ (isUniform18 h), smul_ofRV_eq_ofRV g (isUniform18 (isUniform_paired_eq_gt_add2 h)).1]
  rfl
theorem FintypeDecidableEqIsUniform.tendsto_inclOf_eq_gt_smulOf_zero_add {E : ℕ → Omega → Γ} (hE : FintypeDecidableEqIsUniform E) {y : (Omega → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (inclOf fun i => smulOfRVEq c y (E 0) (E (i + 1))) atTop (𝓝 (aux28 W c y (E 0))) := by
  rw [aux_eq_condProj_smul hy c (hE.paired (a := 0) (b := 1) (by simp))]
  exact hE.tendsto_inclOf_eq_gt (smul_smulOf_eq_smulOf hy c)
end Sec75

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {n : ℕ}
theorem pDigit_zero_zMod_pow : pDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [pDigit]
theorem pDigit_zero_one_zMod : pDigit p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [pDigit, ZMod.val_one]
def ofBijectiveCompOfBijective (D : ImpGeZeroImpOmega W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : Omega → ZMod (p ^ n)) : W.M.F :=
  ofBijectiveSymmComp D β (ofBijectiveTheoremLt p n ∘ L') ⊞₂ ofBijectiveSymmComp D (fun _ _ => c) fun ω => ofBijectiveTheoremLt p n (L ω) + ofBijectiveTheoremLt p n (L' ω)

variable [W.IsDense] (D : ImpGeZeroImpOmega W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, AdmissibleWt p (β i))
omit [W.IsDense] in
theorem isUniform_fin_eq_gt_pDigit_comp {L L' : Omega → ZMod (p ^ n)} (h : IsUniform (paired L L')) :
    IsUniform (paired (ofBijectiveTheoremLt p n ∘ L) (ofBijectiveTheoremLt p n ∘ L')) := isUniform17 h ((ofBijectiveTheoremLt p n).prodCongr (ofBijectiveTheoremLt p n))
omit [W.IsDense] in
theorem ofBijective_comp_eq (β : ℕ → ℝ → ℝ≥0) (L : Omega → ZMod (p ^ n)) : ofBijectiveSymmComp D β (ofBijectiveTheoremLt p n ∘ L) = fn244 D n β L := by
  rw [ofBijectiveSymmComp, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem ofBijective_eq_bigSum_range2 (β : ℕ → ℝ → ℝ≥0) (L L' : Omega → ZMod (p ^ n)) : ofBijectiveCompOfBijective D c β L L' =
    bigSum (Finset.range n) (fun i => D.field118 (β i) (pDigit p i ∘ L')) ⊞₂
      bigSum (Finset.range n) fun i => D.field118 (fun _ => c) fun ω => pDigit p i (L ω) + pDigit p i (L' ω) := by
  rw [ofBijectiveCompOfBijective, ofBijective_comp_eq]
  exact congrArg _ (ofBijective_eq_bigSum_range D fun _ => rfl)
include hβ
theorem smul_ofBijective_eq_ofBijective (g : Ren) (L L' : Omega → ZMod (p ^ n)) (h : IsUniform (paired L L')) :
    g • ofBijectiveCompOfBijective D c β L L' = ofBijectiveCompOfBijective D c β (permute g L) (permute g L') := by
  rw [ofBijectiveCompOfBijective, smulEqSmul]
  exact congrArg₂ _ ((eqvIs_ofBijective_eq D hβ).eqv g _ (isUniform18 (isUniform_fin_eq_gt_pDigit_comp h)))
    ((eqvIs_ofBijective_eq D fun _ => AdmissibleWt.const c).eqv g _ (isUniform18 (isUniform_paired_eq_gt_add2 (isUniform_fin_eq_gt_pDigit_comp h))))
theorem condProj_ofBijective_eq_gt2 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h8 : ∀ i μ, β i μ ≤ ϱ) {L L' : Omega → ZMod (p ^ n)} (h : IsUniform (paired L L')) :
    condProj L (ofBijectiveCompOfBijective D c β L L') = fn244 D n ((fun _ _ => c) ⊓ β) L := by
  rw [← ofBijective_comp_eq, ← condProj_ofBijective_eq_gt D hβ (fun _ => AdmissibleWt.const c) h0 h8 (isUniform_fin_eq_gt_pDigit_comp h)]
  exact condProj_eq_condProj (fun _ _ e => (ofBijectiveTheoremLt p n).injective e) (fun _ _ e => congrArg (ofBijectiveTheoremLt p n) e) _

theorem bigSum_add_one_smulOf (hp : 3 ≤ p) {x : OmegaImpZMod W (n + 1)} (hx : Eqv x)
    (imp2 : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (n + 1) L) (x L) (fn244 D (n + 1) β L)) {L L' : Omega → ZMod (p ^ (n + 1))}
    (h : IsUniform (paired L L')) : Eq7 (bigSumUnivEq W (n + 1) ![L, L']) (smulOfRVEq c x L L') (ofBijectiveCompOfBijective D c β L L') := by
  have hE : IsUniform fun ω α => ![L, L'] α ω := by
    convert isUniform17 h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := isUniform18 (isUniform_paired_eq_gt_add2 h)
  have e₀ : mulSum (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [mulSum]
  have e₁ : mulSum (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [mulSum]
  have := fn282 (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => AdmissibleWt.const c⟩) ![x L', c • ofRV W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.dependsOnRV (isUniform18 h), e₁.symm ▸ (zeroZero_abs_dependsOnRV_and _).1.smul c _ (dependsOnRV_ofRV hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ imp2 L' (isUniform18 h), e₁.symm ▸ aux449 (t := 0) ?_⟩) hp
  · rw [bigSum_univ_eq, bigSum_univ_eq] at this
    have d₀ : ∀ i, eqGtPDigit i (!![0, 1; 1, 1] 0) ![L, L'] = pDigit p i ∘ L' := fun i => by
      funext ω
      simp [eqGtPDigit, mulSum, pDigit_zero_zMod_pow, pDigit_zero_one_zMod]
    have d₁ : ∀ i, eqGtPDigit i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => pDigit p i (L ω) + pDigit p i (L' ω) := fun i => by
      funext ω
      simp [eqGtPDigit, mulSum, pDigit_zero_one_zMod]
    simp only [d₀, d₁] at this
    rw [ofBijective_eq_bigSum_range2]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • ofRV W _) ⊞₂ _ = fn244 D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (add_eq_and_smul (γ := fun _ => 1) (fun _ => AdmissibleWt.const 1) hβ c hS).2.1, eq_gt_one_eq_ofRV hS]

omit [W.IsDense] in
theorem pred_ofBijective {Ξ f3 : W.M.F} (opposite2 : RFiltration.Opposite Ξ f3) {L L' : Omega → ZMod (p ^ n)} (h : IsUniform (paired L L'))
    (pred5 : ∀ i < n, ∀ y, DependsOnRV (paired (pDigit p i ∘ L) (pDigit p i ∘ L')) y → RFiltration.Pred64 Ξ f3 y) :
    RFiltration.Pred64 Ξ f3 (ofBijectiveCompOfBijective D c β L L') := by
  have cone := (coneClosed_abs_pred W.mass opposite2).cone
  have isUniform : ∀ i < n, IsUniform (paired (pDigit p i ∘ L) (pDigit p i ∘ L')) := fun i hi => isUniform_paired_iff_isUniform.2
    ⟨(isUniform19 h).comp (cardDiv_pDigit_zMod_pow hi), (isUniform18 h).comp (cardDiv_pDigit_zMod_pow hi),
      (indep12 h).mono (fun _ _ e => congrArg (pDigit p i) e) fun _ _ e => congrArg (pDigit p i) e⟩
  rw [ofBijective_eq_bigSum_range2]
  refine cone.box _ (cone.bigSum fun i hi => ?_) _ (cone.bigSum fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact pred5 i hi _ (((D.eqv _ (hβ i)).dependsOnRV (isUniform18 (isUniform i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact pred5 i hi _ (((D.eqv _ (AdmissibleWt.const c)).dependsOnRV (isUniform18 (isUniform_paired_eq_gt_add2 (isUniform i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem iInf_bigSum_eq_iInf_bigSum {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : DependsOnRV (E a) x) (hy : DependsOnRV (E a) y) :
    iInfGeZero (bigSumUnivEq W n E) x y = iInfGeZero (bigSumRangeEq2 W n (E a)) x y := by
  obtain ⟨isUniform, ind⟩ := isUniform_eq_gt_iff.1 hE
  have basic : ∀ α, InPolar (bigSumRangeEq2 W n (E α)) ∧ DependsOnRV (E α) (bigSumRangeEq2 W n (E α)) := fun α => by
    obtain ⟨Z, -, eqGt5⟩ := isUniform_and_indep_of_exists_omega Unit (isUniform α).1
    obtain ⟨B, hB, -⟩ := (isUniform α).aux426 eqGt5.symm
    exact (pred_bigSum_of_opposite_bigSum (D := D) (isUniform α) hB).2.1
  obtain ⟨𝒦, flat, mem, inPolar⟩ := zeroMem_and_mem_and_mem_inPolar ind basic
  rw [bigSumUnivEq, ← Finset.insert_erase (Finset.mem_univ a), bigSum_insert_eq_bigSum flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine iInf_eq_iInf7 (indep6 hE a).symm (inPolar _ ((zeroZero flat).bigSum fun α _ => mem α))
    ((zeroZero_abs_dependsOnRV_and _).1.bigSum fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem aux33 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h8 : ∀ i μ, β i μ ≤ ϱ) {x : OmegaImpZMod W (n + 1)} (hx : Eqv x)
    (imp2 : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (n + 1) L) (x L) (fn244 D (n + 1) β L))
    {E : ℕ → Omega → ZMod (p ^ (n + 1))} (hE : FintypeDecidableEqIsUniform E) :
    nrm (aux28 W c x (E 0)) ^ 2 +
      iInfGeZero (bigSumRangeEq2 W (n + 1) (E 0)) (aux28 W c x (E 0)) (fn244 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        nrm (fn244 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have h6 := hE.paired (a := 0) (b := 1) (by simp)
  have lim := hE.tendsto_inclOf_eq_gt (smul_ofBijective_eq_ofBijective D c hβ)
  rw [condProj_ofBijective_eq_gt2 D c hβ h0 h8 h6] at lim
  refine nrm_pow_add_iInf (hE.tendsto_inclOf_eq_gt_smulOf_zero_add hx c) lim fun N => ?_
  have hN : IsUniform fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, eqGt5⟩ := isUniform_and_indep_of_exists_omega Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.aux426 eqGt5.symm
  obtain ⟨f3, opposite2, -, -, -, pred5⟩ := pred_bigSum2 (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, f3, opposite2, fun i hi => ⟨?_, ?_⟩, (iInf_bigSum_eq_iInf_bigSum D hN 0 ((eqv_aux3 hx c).dependsOnRV (isUniform19 h6))
    ((eqvIs4 fun i => (AdmissibleWt.const c).min (hβ i).1).eqv.dependsOnRV (isUniform19 h6))).ge⟩
  · exact pred_ofBijective D c hβ opposite2 (hE.paired (by simp)) fun m hm y hy => pred5 m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.paired (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (Omega → ZMod (p ^ (n + 1))) → (Omega → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : Ren) L L', IsUniform (paired L L') → g • z L L' = z (permute g L) (permute g L')) →
        DependsOnRV (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show permute g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show permute g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (bigSum_iff_bigSum_comp (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (smul_smulOf_eq_smulOf hx c)) (fix _ (smul_ofBijective_eq_ofBijective D c hβ))).2 ?_
    convert bigSum_add_one_smulOf D c hβ hp hx imp2 h using 2
    funext b
    fin_cases b <;> rfl

end CoreLib.ModP.NSFintypeDecidableEq

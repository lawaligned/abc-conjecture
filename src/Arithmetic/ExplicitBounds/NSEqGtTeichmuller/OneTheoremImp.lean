import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroEqGt

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def oneTheoremImp {σ ι : Type} (n : ℕ) (e : σ → ι) (v : VarT fun _ : σ => n) : VarT fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem injective_oneTheorem {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (oneTheoremImp n e) := fun v w h => by
  have h₁ := congrArg (fun u : VarT fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : VarT fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem wdeg_mapDomain_oneTheorem_eq (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : Mon fun _ : σ => n) : wdeg p ω (Finsupp.mapDomain (oneTheoremImp n e) a) = wdeg p (ω ∘ e) a := by
  simp only [wdeg, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : VarT fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * varWt p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem eq_mapDomain_oneTheorem {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (VarT fun _ : σ => n) R}
    {b : Mon fun _ : ι => n} (hb : b ∈ (rename (oneTheoremImp n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (oneTheoremImp n e) a := by
  classical
  rw [support_rename_of_injective (injective_oneTheorem he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_oneTheorem_mem_wtLE {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : NSEq.AlgEqGt K n σ} (hA : A ∈ wtLE p _ K (ω ∘ e) γ) : rename (oneTheoremImp n e) A ∈ wtLE
        p _ K ω γ := by
  refine mem_wtLE_dep_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := eq_mapDomain_oneTheorem he hb
  rw [wdeg_mapDomain_oneTheorem_eq]
  exact mem_wtLE_dep_iff.1 hA a ha

private theorem rename_mem_wtGE {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : NSEq.AlgEqGt K n σ} (hA : A ∈ wtGE p _ K (ω ∘ e) γ) : rename (oneTheoremImp n e) A ∈ wtGE
        p _ K ω γ := by
  refine mem_wtGE_dep_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := eq_mapDomain_oneTheorem he hb
  rw [wdeg_mapDomain_oneTheorem_eq]
  exact mem_wtGE_dep_iff.1 hA a ha

omit [Fact p.Prime] in
private theorem rename_oneTheorem_genPt_eq {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (oneTheoremImp n e) ((genPt p (fun _ : σ => n) R s).coeff j) =
      (genPt p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [genPt, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [genPt, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem map_genPt_eq_gt {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((genPt p (fun _ : σ => n) R s).coeff j) =
      (genPt p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [genPt, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [genPt, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem eqGt_eq_rename_oneTheorem (e : σ → ι) : NSEq.eqGt10 p K n e = rename (oneTheoremImp n e) := by
  refine algHom_ext fun v => ?_
  have fn94 : v.1.2 < n := v.2
  simp only [NSEq.eqGt10, ev, aeval_X, rename_X, genPt, WittVector.coeff_mk, fn94, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem rename_eq_eq_gt_one {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : WittPt p ι S)
    (A : NSEq.AlgEqGt K n σ) : ev K _ x (rename (oneTheoremImp n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem eqGt_eq_gt_map {κ : Type} (e : σ → ι) (r : WittPt p κ (NSEq.AlgEqGt K n σ)) (F :
    NSEq.AlgEqGt K n κ) :
    NSEq.eqGt10 p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (NSEq.eqGt10 p K n e).toRingHom (r i)) F := by
  have key : (NSEq.eqGt10 p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (NSEq.eqGt10 p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def renameEqOneTheorem (e : σ → ι) :
    Alg (NSEq.AlgEqGt K n σ)
        (fun _ : σ => n) →+* Alg (NSEq.AlgEqGt K n ι) (fun _ : ι => n) :=
  (rename (R := NSEq.AlgEqGt K n ι) (oneTheoremImp n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (oneTheoremImp n e)).toRingHom)

private theorem field_rename_oneTheorem_eq (e : σ → ι) (A : NSEq.AlgEqGt K n σ) :
    field42 p _ K (rename (oneTheoremImp n e) A) = renameEqOneTheorem K e (field42 p _ K A) := by
  have h₁ (s : σ) : WittVector.map (renameEqOneTheorem K e)
      (WittPt.map (C : NSEq.AlgEqGt K n σ →+* Alg (NSEq.AlgEqGt K n σ)
          (fun _ : σ => n)) (genPt p (fun _ : σ => n) K) s) =
      WittPt.map (C : NSEq.AlgEqGt K n ι →+* Alg (NSEq.AlgEqGt K n ι)
          (fun _ : ι => n)) (genPt p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [WittPt.map, WittVector.map_coeff, renameEqOneTheorem, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, rename_oneTheorem_genPt_eq]
  have h₂ (s : σ) : WittVector.map (renameEqOneTheorem K e) (genPt p
      (fun _ : σ => n) (NSEq.AlgEqGt K n σ) s) =
      genPt p (fun _ : ι => n) (NSEq.AlgEqGt K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, renameEqOneTheorem, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [map_genPt_eq_gt, rename_oneTheorem_genPt_eq]
  have key : (field42 p (fun _ : ι => n) K).toRingHom.comp (rename (oneTheoremImp n e)).toRingHom =
      (renameEqOneTheorem K e).comp (field42 p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameEqOneTheorem, field42, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, field42, ev,
        aeval_X]
      rw [← WittVector.map_coeff (renameEqOneTheorem K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem eqGt_eq_mapDomain_oneTheorem {e : σ → ι} (he : Function.Injective e) (I : Mon fun _ : σ => n)
    (A : NSEq.AlgEqGt K n σ) :
    NSEq.eqGt10 p K n e (D p K I A) = D p K (Finsupp.mapDomain (oneTheoremImp n e) I)
        (NSEq.eqGt10 p K n e A) := by
  rw [eqGt_eq_rename_oneTheorem]
  change rename (oneTheoremImp n e) ((field42 p _ K A).coeff I) = (field42 p _ K (rename (oneTheoremImp n e) A)).coeff _
  rw [field_rename_oneTheorem_eq]
  simp only [renameEqOneTheorem, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (injective_oneTheorem he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem eqGt_inclOf_eq_inclOf (e : σ → ι) (h : MvPolynomial σ K) :
    NSEq.eqGt10 p K n e (inclOf p _ K h) = inclOf p _ K (rename e h) := by
  rw [eqGt_eq_rename_oneTheorem]
  have key : (rename (oneTheoremImp n e)).comp (inclOf p (fun _ : σ => n) K) =
      (inclOf p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, inclOf, aeval_X, rename_X, map_pow, rename_oneTheorem_genPt_eq]
  exact DFunLike.congr_fun key h

private theorem relSpan_map_eqGt_toLinearMap {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : WittPt p κ
    (NSEq.AlgEqGt K n σ))
    (r' : WittPt p κ' (NSEq.AlgEqGt K n ι)) (k : ℕ) (h6 : Function.Injective e')
    (hr : ∀ i, NSEq.LtCoeffEq n (WittVector.map (NSEq.eqGt10 p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (Arithmetic2.relSpan p K n k r).map (NSEq.eqGt10 p K n e).toLinearMap ≤ Arithmetic2.relSpan p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (oneTheoremImp n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_wtGE p K h6 1 1 (by rwa [Pi.one_comp])
  · exact rename_oneTheorem_mem_wtLE p K h6 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [rename_eq_eq_gt_one, eqGt_eq_gt_map]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem fintypeImp29 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    NSEq.FintypeImpInjective p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (oneTheoremImp n e) I, ?_, eqGt_eq_mapDomain_oneTheorem p K he I⟩,
    fun S _ _ x A => by rw [eqGt_eq_rename_oneTheorem]; exact rename_eq_eq_gt_one p K e x A, eqGt_inclOf_eq_inclOf p K e,
    fun e' r r' k h6 hr => relSpan_map_eqGt_toLinearMap p K e e' r r' k h6 hr⟩
  · rw [eqGt_eq_rename_oneTheorem]
    exact rename_oneTheorem_mem_wtLE p K he τ γ hA
  · rw [wdeg_mapDomain_oneTheorem_eq, Pi.one_comp]

end ExplicitBounds2.NSEqGtTeichmuller

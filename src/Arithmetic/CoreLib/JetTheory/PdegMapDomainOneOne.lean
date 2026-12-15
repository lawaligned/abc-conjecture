module
public import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSPred2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def fn181 (I : Mon dep) : TruncDual p dep K N := (lcoeff K I).comp (TruncJets p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem eq_alg_dep_coeff (I : Mon dep) (Q : TruncJets p dep K N) : fn181 p K N I Q = (Q : Alg K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem eq_zero_of_mem_annih {M : Submodule K (Alg K dep)} {φ : TruncDual p dep K N} :
    φ ∈ annih p dep K N M ↔ ∀ Q : TruncJets p dep K N, (Q : Alg K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_one_alg_dep {I : Mon dep} (hI : wdeg p 1 I < N) : (monomial I 1 : Alg K dep) ∈ TruncJets p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem mon_dep_abs_wdeg_one_lt_finite (N : ℝ) : {I : Mon dep | wdeg p 1 I < N}.Finite :=
  (mon_dep_abs_wdeg (p := p) N).subset fun a (h : wdeg p 1 a < N) => (h.le : wdeg p 1 a ≤ N)

omit [DecidableEq ι] in
theorem eq_sum_mem_monDep (φ : TruncDual p dep K N) :
    φ = ∑ I ∈ (mon_dep_abs_wdeg_one_lt_finite (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_one_alg_dep ((mon_dep_abs_wdeg_one_lt_finite N).mem_toFinset.1 I.2)⟩ • fn181 p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (mon_dep_abs_wdeg_one_lt_finite (p := p) (dep := dep) N).toFinset.attach,
      (Q : Alg K dep).coeff I.1 • (⟨monomial I.1 1, monomial_one_alg_dep ((mon_dep_abs_wdeg_one_lt_finite N).mem_toFinset.1 I.2)⟩ :
        TruncJets p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : Alg K dep).coeff I) : Alg K dep)]
    conv_lhs => rw [(Q : Alg K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (mem_wtLT_dep_iff.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, eq_alg_dep_coeff, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem annih_dep_restrictSupport_eq (U : Set (Mon dep)) :
    annih p dep K N (restrictSupport K U) = Submodule.span K (fn181 p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [eq_sum_mem_monDep φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [eq_zero_of_mem_annih.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine eq_zero_of_mem_annih.2 fun Q hQ => ?_
    rw [eq_alg_dep_coeff]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annih_dep_wtLT_dep : annih p dep K N (wtLT p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => eq_zero_of_mem_annih.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem annih_dep_wtGE_dep : annih p dep K N (wtGE p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine eq_zero_of_mem_annih.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (mem_wtLT_dep_iff.1 Q.2 a ha) (not_lt.2 (mem_wtGE_dep_iff.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annih_dep_map_dualMap {u u' : Module.End K (TruncJets p dep K N)} {g : Alg K dep →ₗ[K] Alg K dep}
    (hu : ∀ Q, (u Q : Alg K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (Alg K dep)) :
    (annih p dep K N M).map u.dualMap = annih p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine eq_zero_of_mem_annih.2 fun Q hQ => eq_zero_of_mem_annih.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, eq_zero_of_mem_annih.2 fun Q hQ => eq_zero_of_mem_annih.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def pdegMapDomainOneOne (p : ℕ) (a : Mon dep) : ι → ℕ := pdeg p (a.mapDomain oneOneSubOne)

variable (p dep) in
def pow5 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem wdeg_eq_pow_dep (ω : ι → ℝ) (a : Mon dep) : wdeg p ω a = pow5 p dep ω (pdeg p a) := wdeg_eq_sum_pdeg_div ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_oneOne_dep_eq (a : Mon dep) : (a.mapDomain (oneOneSubOne (dep := dep))).mapDomain oneOneSubOne = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (oneOneSubOne ∘ oneOneSubOne : VarT dep → VarT dep) = id := funext oneOne_eq
  rw [this, Finsupp.mapDomain_id]

theorem weightEq_eq_pow_dep (ω : ι → ℝ) (a : Mon dep) : weightEqGt p ω a = pow5 p dep ω (pdegMapDomainOneOne p a) := by
  rw [pdegMapDomainOneOne, ← wdeg_eq_pow_dep, ← weightEq_mapDomain_oneOne_eq, mapDomain_oneOne_dep_eq]

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_add_eq_pdeg_add_pdeg (a b : Mon dep) : pdeg p (a + b) = pdeg p a + pdeg p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_zero_mon_dep_eq_zero : pdeg p (0 : Mon dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem pdeg_single_one_eq_one_eq_pow (v : VarT dep) (s : ℕ) : pdeg p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [pdeg, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem pdegMap_add_eq_pdegMap (a b : Mon dep) : pdegMapDomainOneOne p (a + b) = pdegMapDomainOneOne p a + pdegMapDomainOneOne p b := by
  rw [pdegMapDomainOneOne, Finsupp.mapDomain_add, pdeg_add_eq_pdeg_add_pdeg, pdegMapDomainOneOne, pdegMapDomainOneOne]

omit [Fact p.Prime] [Fintype ι] in
theorem pdegMap_zero_mon_dep : pdegMapDomainOneOne p (0 : Mon dep) = 0 := by
  rw [pdegMapDomainOneOne, Finsupp.mapDomain_zero, pdeg_zero_mon_dep_eq_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem pdegMap_single_eq_single (v : VarT dep) (s : ℕ) :
    pdegMapDomainOneOne p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (oneOneSubOne v).1.2 * s) := by
  rw [pdegMapDomainOneOne, Finsupp.mapDomain_single, pdeg_single_one_eq_one_eq_pow]
  rfl

omit [DecidableEq ι] in
theorem mon_dep_abs_weightEq (N : ℝ) : {a : Mon dep | weightEqGt p 1 a < N}.Finite := by
  refine ((mon_dep_abs_wdeg_one_lt_finite (p := p) (dep := dep) N).image (Finsupp.mapDomain oneOneSubOne)).subset fun a ha => ?_
  refine ⟨a.mapDomain oneOneSubOne, ?_, mapDomain_oneOne_dep_eq a⟩
  rwa [Set.mem_ofPred_eq, ← weightEq_mapDomain_oneOne_eq, mapDomain_oneOne_dep_eq]

omit [DecidableEq ι] in
theorem finite_restrictSupport_dep_one (N : ℝ) : Module.Finite K (restrictSupportAbsWeightEq p dep K 1 N) :=
  have := (mon_dep_abs_weightEq (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_restrictSupport_dep_one (N : ℝ) : Module.finrank K (restrictSupportAbsWeightEq p dep K 1 N) = Module.finrank K (TruncDual p dep K N) := by
  rw [finrank_truncDual_dep_eq_dep]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem ker_eq_dep_one (π : Alg K dep →ₗ[K] TruncDual p dep K N) (hlt : (restrictSupportAbsWeightEq p dep K 1 N).map π = ⊤)
    (h6 : (fn100 p dep K 1 N).map π = ⊥) : LinearMap.ker π = fn100 p dep K 1 N := by
  classical
  have hle : fn100 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 h6
  refine le_antisymm (fun φ hφ => ?_) hle
  have := finite_restrictSupport_dep_one (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (restrictSupportAbsWeightEq p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_restrictSupport_dep_one N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : restrictSupportAbsWeightEq p dep K 1 N ⊔ fn100 p dep K 1 N = ⊤ := by
    rw [restrictSupportAbsWeightEq, fn100, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : restrictSupportAbsWeightEq p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end CoreLib.JetTheory.Jet.NSPred2

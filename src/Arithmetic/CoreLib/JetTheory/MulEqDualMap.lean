module
public import Arithmetic.CoreLib.JetTheory.ConstantCoeffProdVarDepEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSPred2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem eq_zero68 {I : Mon dep} (hI : N ≤ wdeg p 1 I) (Q : TruncJets p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := pdeg_eq_pdeg_add2 ha
  have h1 : wdeg p 1 b = wdeg p 1 (a + I) := by rw [wdeg_eq_pow_dep, wdeg_eq_pow_dep, hab, pdeg_add_eq_pdeg_add_pdeg]
  have h2 := mem_wtLT_dep_iff.1 Q.2 b hb
  have h3 := zero_le36 (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [wdeg_add_eq_wdeg_add_wdeg] at h1
  linarith

theorem le_wdeg_one {I : Mon dep} {l : ι} (h : p ^ dep l ≤ pdeg p I l) : (p : ℝ) ≤ wdeg p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [wdeg_eq_sum_pdeg_div]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ pdeg p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : Alg A dep} {ν : ι → ℕ → A}

theorem restrictSupport_mon_dep_abs (h : ZeroConstantCoeffEq p T) (hν : ∀ l i, ν l i ∈ spanAbsExistsPdegEq p K T (Pi.single l (p ^ i)))
    (hT : Pred3 p K ν T) (ε : A →ₗ[K] TruncDual p dep K N) (hε : ∀ I, ε (T.coeff I) = fn181 p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : Mon dep | S (pdegMapDomainOneOne p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      annih p dep K N (restrictSupport K {a : Mon dep | ¬ S (pdeg p a)}) := by
  rw [annih_dep_restrictSupport_eq]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, gen_dep_monomial_one_mem_spanAbs_pdegMap h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h6⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show pdegMapDomainOneOne p a = pdeg p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, h6, hε]
end image

variable (p K N) in
def fn160 : Module.End K (TruncJets p dep K N) →ₗ[K] TruncDual p dep K N := LinearMap.llcomp K _ _ _ (fn181 p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mul_eq_dualMap (u u' : Module.End K (TruncJets p dep K N)) :
    fn160 p K N (u * u') = u'.dualMap (fn160 p K N u) := rfl

theorem eq_eq_of_exists [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : ZeroEqOneEqOne p c) (hN : N ≤ p) :
    ∃ π : Alg K dep →ₗ[K] TruncDual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : Mon dep | S (pdegMapDomainOneOne p a)}).map π =
        annih p dep K N (restrictSupport K {a : Mon dep | ¬ S (pdeg p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (Alg K dep)), B.map π = annih p dep K N M →
        (B.map (LinearMap.mulLeft K (prodVarTDep p dep c K z))).map π =
          annih p dep K N (M.comap (translate dep K (intPt p K z)).toLinearMap) := by
  obtain ⟨t, ht, h6, h8⟩ := end_truncJets_dep_zeroEq (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h9, x2⟩ := ht.injective_and_zeroConstant_and
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h10 : ∀ I l i, dep l ≤ i → p ^ i ≤ pdeg p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [h9, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h6]
    exact eq_zero68 (hN.trans (le_wdeg_one ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, x3⟩ := hT.aux228 hc K (Finset.univ.sup dep) fun I l => h10 I l _ (hM l)
  have h11 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact h10 I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : Pred3 p K ν T := x3 ▸ pred_prod_mem_range hp h11 _
  have hε : ∀ I, ((fn160 p K N).comp f.toLinearMap) (T.coeff I) = fn181 p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h9, eq_alg_dep_coeff, ← constantCoeff_eq_coeff (p := p), ← h6]
    rfl
  refine ⟨_, restrictSupport_mon_dep_abs hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (prodVarTDep p dep c K z)) = val t (intPt p K z) := by
    rw [gen_dep_prodVar_dep hc.zero h11 hM, ← x3, ← x2, WittPt.map_intPt_eq_intPt]
  have hinv : ∀ y y' : WittPt p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [h8, h8, ← translate_dep_add_eq, h, translate_dep_zero_wittPt, AlgHom.id_apply]
  rw [← annih_dep_map_dualMap (h8 (intPt p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, mul_eq_dualMap]

end CoreLib.JetTheory.Jet.NSPred2

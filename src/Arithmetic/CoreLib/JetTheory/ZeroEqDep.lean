module
public import Arithmetic.CoreLib.JetTheory.CoeffEqSumMem
public import Arithmetic.CoreLib.JetTheory.WeightEqGt

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.ImpEndImp
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem eq121 [Infinite K] {P Q : Alg K dep} (h : ∀ y : WittPt p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : WittPt p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [eq_one_coeff_one, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : Mon dep →₀ E}

def fn30 (t : Mon dep →₀ E) (φ : Module.Dual K E) : Alg K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_eq2 (φ : Module.Dual K E) (I : Mon dep) : (fn30 t φ).coeff I = φ (t I) := by
  classical
  rw [fn30, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem support_subset_support (φ : Module.Dual K E) : (fn30 t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeff_eq2] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem dep_eq (φ : Module.Dual K E) (y : WittPt p ι K) : ev K dep y (fn30 t φ) = φ (val t y) := by
  rw [dep_eq_sum_mem y _ (support_subset_support φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeff_eq2, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem map_algebraMap_eq (y : WittPt p ι K) : WittPt.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [WittPt.map]

theorem aux345 {A : Type} [CommRing A] (t : Mon dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : Alg A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : Alg A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem translate_dep_eq_comp (h : ZeroEqOneAddWittPt p K t) (φ : Module.Dual K E) (y : WittPt p ι K) :
    translate dep K y (fn30 t φ) = fn30 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  eq121 (p := p) fun x => by
    rw [dep_translate_dep_eq, map_algebraMap_eq, dep_eq, dep_eq, h.add]
    rfl

theorem eq_comp_mulRight (h : ZeroEqOneAddWittPt p K t) (φ : Module.Dual K E) (J : Mon dep) :
    D p K J (fn30 t φ) = fn30 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  eq121 (p := p) fun y => by
    rw [← translate_dep_coeff_eq, translate_dep_eq_comp h, coeff_eq2, dep_eq]
    rfl

theorem mul_eq_sum_mem (h : ZeroEqOneAddWittPt p K t) (I J : Mon dep) : t I * t J = ∑ L ∈ t.support, fn64 p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff_eq_sum_mem (p := p) I J (fn30 t φ) (support_subset_support φ)
  rw [eq_comp_mulRight h, coeff_eq2] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_eq2, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem mem_wtLT_dep_one {γ : ℝ} {Q : Alg K dep} (I : Mon dep) (h : Q ∈ wtLT p dep K 1 γ) :
    D p K I Q ∈ wtLT p dep K 1 (γ - wdeg p 1 I) := by
  refine mem_wtLT_dep_iff.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := pdeg_eq_pdeg_add2 ha
  have h6 : wdeg p 1 b = wdeg p 1 a + wdeg p 1 I := by
    rw [← wdeg_add_eq_wdeg_add_wdeg, wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pdeg, map_add, Pi.add_apply]
  have := mem_wtLT_dep_iff.mp h b hb
  linarith

theorem mem_truncJets_dep2 {N : ℝ} (I : Mon dep) (Q : Alg K dep) (h : Q ∈ TruncJets p dep K N) : D p K I Q ∈ TruncJets p dep K N := by
  refine mem_wtLT_dep_iff.mpr fun a ha => ?_
  have h1 := mem_wtLT_dep_iff.mp (mem_wtLT_dep_one I h) a ha
  have h2 : 0 ≤ wdeg p 1 I := zero_le36 (fun _ => zero_le_one) I
  linarith

theorem eq_zero63 {N : ℝ} {I : Mon dep} (hI : N < wdeg p 1 I) {Q : Alg K dep} (h : Q ∈ TruncJets p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_wtLT_dep_iff.mp (mem_wtLT_dep_one I h) a ha
  have h2 : 0 ≤ wdeg p 1 a := zero_le36 (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def fn74 (N : ℝ) : Mon dep →₀ Module.End K (TruncJets p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (mem_truncJets_dep2 I)) <|
    (mon_dep_abs_wdeg (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (eq_zero63 (not_le.mp hlt) Q.2))

theorem dep_alg_dep_eq {N : ℝ} (I : Mon dep) (Q : TruncJets p dep K N) : (fn74 p dep K N I Q : Alg K dep) = D p K I Q := rfl

theorem dep_pow_alg_dep {N : ℝ} (I : Mon dep) (k : ℕ) (Q : TruncJets p dep K N) :
    ((fn74 p dep K N I ^ k) Q : Alg K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, dep_alg_dep_eq, ih]

theorem dep_alg_dep_eq_translate_dep {N : ℝ} (y : WittPt p ι K) (Q : TruncJets p dep K N) :
    (val (fn74 p dep K N) y Q : Alg K dep) = translate dep K y Q := by
  have hs : (field42 p dep K (Q : Alg K dep)).support ⊆ (fn74 p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← eq_field_dep_coeff, ← dep_alg_dep_eq] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [translate, add_comm, mul_mul _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [genPt_eq, ← algebraMap_eq, dep_map_algebraMap_monomial, LinearMap.smul_apply, Submodule.coe_smul, dep_alg_dep_eq, mul_comm,
    Algebra.smul_def]

theorem zeroEq_dep (N : ℝ) : ZeroEqOneAddWittPt p K (fn74 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [dep_alg_dep_eq, zero_eq8]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, dep_alg_dep_eq_translate_dep, dep_alg_dep_eq_translate_dep, dep_alg_dep_eq_translate_dep, translate_dep_add_eq])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem mem_truncJets_dep (Q : Alg K dep) : ∃ N : ℝ, Q ∈ TruncJets p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (wdeg p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : wdeg p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end CoreLib.JetTheory.Jet.ImpEndImp

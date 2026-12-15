module
public import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.ImpEndImp
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def fn64 (I J L : Mon dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem monomial_one_coeff_eq (I J L : Mon dep) : (D p A J (monomial L 1)).coeff I = (fn64 p I J L : A) := by
  have h := map_eq_map9 (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem pdeg_eq_pdeg_add_pdeg [DecidableEq ι] {I J L : Mon dep} (h : fn64 p I J L ≠ 0) : pdeg p L = pdeg p I + pdeg p J := by
  obtain ⟨b, hb, hw⟩ := pdeg_eq_pdeg_add2 (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem eq430 (I J L : Mon dep) : fn64 p I J L = fn64 p J I L := by
  unfold fn64
  rw [← constantCoeff_eq_coeff (p := p) I, ← constantCoeff_eq_coeff (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (commute4 I J).eq]

theorem coeff_eq_sum_mem (I J : Mon dep) (Q : Alg A dep) {s : Finset (Mon dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, fn64 p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, monomial_one_coeff_eq, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem dep_eq_sum_mem (z : WittPt p ι S) (Q : Alg A dep) {s : Finset (Mon dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem dep_map_algebraMap_monomial {B : Type} [CommRing B] [Algebra B S] (y : WittPt p ι A) (I : Mon dep) :
    ev B dep (WittPt.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, WittPt.map, map_finsuppProd]

theorem dep_zero_wittPt_eq (Q : Alg A dep) : ev A dep (0 : WittPt p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := eq_map_ringHom (Algebra.ofId A S) (0 : WittPt p ι A) Q
  have h0 : WittPt.map (Algebra.ofId A S : A →+* S) (0 : WittPt p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, zero_eq5] at h
  exact h.symm

theorem eq_coeff_mul2 {T : Alg A dep}
    (h : ∀ x y : WittPt p ι (Alg (Alg A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : Mon dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (WittPt.map (C : Alg A dep →+* Alg (Alg A dep) dep) (genPt p dep A)) T = C T := by
    have := eq_map_ringHom (IsScalarTower.toAlgHom A (Alg A dep) (Alg (Alg A dep) dep)) (genPt p dep A) T
    rw [genPt_eq] at this
    exact this.symm
  have h2 : ev A dep (genPt p dep (Alg A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (genPt p dep (Alg A dep)) = mapAlgHom (Algebra.ofId A (Alg A dep)) := by
      refine algHom_ext fun v => ?_
      rw [eq_one_coeff_one]
      simp [genPt, v.2]
      rfl
    rw [this]
    rfl
  rw [eq_field_dep_coeff, field42, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem dep_add_eq_dep_mul_dep {T : Alg A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : WittPt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [mul_mul x y T (s := (field42 p dep A T).support ∪ T.support) Finset.subset_union_left,
    dep_eq_sum_mem y T (s := (field42 p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem mul_mem2 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem sum_mem_smul_mem [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : Mon dep) (s : Finset (Mon dep)) {t : Mon dep → E} (h : ∀ L, pdeg p L = pdeg p I + pdeg p J → t L ∈ M) :
    ∑ L ∈ s, fn64 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : fn64 p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (pdeg_eq_pdeg_add_pdeg h0)) _

end CoreLib.JetTheory.Jet.ImpEndImp

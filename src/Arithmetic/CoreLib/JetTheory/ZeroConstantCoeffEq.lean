module
public import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
public import Arithmetic.CoreLib.JetTheory.WeightEqGt
import Arithmetic.CoreLib.JetTheory.DepSingleVerschiebungOneAdd
import Arithmetic.CoreLib.JetTheory.ZeroEqDep

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure ZeroConstantCoeffEq {A : Type} [CommRing A] (T : Alg A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : WittPt p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def spanAbsExistsPdegEq (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : Alg A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, pdeg p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : Alg A dep}

theorem ZeroConstantCoeffEq.eq_coeff_mul (h : ZeroConstantCoeffEq p T) (I : Mon dep) : D p A I T = C (T.coeff I) * T := by
  exact ImpEndImp.eq_coeff_mul2 (h.add _) I

theorem ZeroConstantCoeffEq.mul_mem4 (K : Type) [CommRing K] [Algebra K A] (h : ZeroConstantCoeffEq p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ spanAbsExistsPdegEq p K T w) (hy : y ∈ spanAbsExistsPdegEq p K T w') : x * y ∈ spanAbsExistsPdegEq p K T (w + w') := by
  refine ImpEndImp.mul_mem2 ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := ImpEndImp.coeff_eq_sum_mem (p := p) I J T (Finset.Subset.refl _)
  rw [h.eq_coeff_mul, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact ImpEndImp.sum_mem_smul_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem ZeroConstantCoeffEq.coeff_single_dsimp_only (hp : (p : A) = 0) (h : ZeroConstantCoeffEq p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := ImpEndImp.dep_singleVerschiebung_one_add h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (ImpEndImp.dep_singleVerschiebung_one_pow (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (ImpEndImp.aevalEq_coeff_eq_coeff ⟨(l, i + 1), hi⟩ T s))

theorem ZeroConstantCoeffEq.coeff_single_pow_eq (hp : (p : A) = 0) (h : ZeroConstantCoeffEq p T) (v : VarT dep) (fn94 : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← ImpEndImp.dep_singleVerschiebung_one_add h.zero (h.add _), fn94, ImpEndImp.dep_singleVerschiebung_dep_eq, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : Mon dep →₀ E}

theorem ZeroEqOneAddWittPt.commute5 (h : ZeroEqOneAddWittPt p K t) (I J : Mon dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, ImpEndImp.mul_eq_sum_mem h, ImpEndImp.mul_eq_sum_mem h]
  exact Finset.sum_congr rfl fun L _ => by rw [ImpEndImp.eq430]

theorem ZeroEqOneAddWittPt.mul_mem4 (h : ZeroEqOneAddWittPt p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ fn256 p K t S) (hy : y ∈ fn256 p K t S') : x * y ∈ fn256 p K t S'' := by
  refine ImpEndImp.mul_mem2 ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, tendstoAtTop, rfl⟩
  rw [ImpEndImp.mul_eq_sum_mem h]
  exact ImpEndImp.sum_mem_smul_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI tendstoAtTop, rfl⟩

theorem ZeroEqOneAddWittPt.injective_and_zeroConstant_and (h : ZeroEqOneAddWittPt p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : Alg A dep), Function.Injective f ∧ ZeroConstantCoeffEq p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : WittPt p ι K, f (ev A dep (WittPt.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.commute5 I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := ImpEndImp.aux345 t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => ImpEndImp.dep_add_eq_dep_mul_dep fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [ImpEndImp.coeff_eq_sum_mem I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, ImpEndImp.mul_eq_sum_mem h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [ImpEndImp.dep_eq_sum_mem _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [ImpEndImp.dep_map_algebraMap_monomial, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem end_truncJets_dep_zeroEq (N : ℝ) : ∃ t : Mon dep →₀ Module.End K (TruncJets p dep K N), ZeroEqOneAddWittPt p K t ∧
    (∀ I Q, (t I Q : Alg K dep) = D p K I Q) ∧ ∀ (y : WittPt p ι K) Q, (val t y Q : Alg K dep) = translate dep K y Q := by
  exact ⟨ImpEndImp.fn74 p dep K N, ImpEndImp.zeroEq_dep N, ImpEndImp.dep_alg_dep_eq, ImpEndImp.dep_alg_dep_eq_translate_dep⟩

theorem single_dsimp_only_omega [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : VarT dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : VarT dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := ImpEndImp.mem_truncJets_dep (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (ImpEndImp.zeroEq_dep (p := p) (dep := dep) (K := K) N).injective_and_zeroConstant_and
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have h6 := congrArg f (hT.coeff_single_dsimp_only hp l i s hi)
  rw [map_pow, hf, hf] at h6
  exact (ImpEndImp.dep_pow_alg_dep _ p ⟨Q, hN⟩).symm.trans (by rw [h6, ImpEndImp.dep_alg_dep_eq])

theorem pow_mem_span_pow_mon (I : Mon dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : Mon dep, pdeg p J = k • pdeg p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [pdeg], by rw [pow_zero, zero_eq8]⟩
  | succ k ih =>
    rw [pow_succ]
    refine ImpEndImp.mul_mem2 (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, tendstoAtTop, rfl⟩ _ rfl
    rw [mul_eq_sum_mem_monAbs_eq_pdeg]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← tendstoAtTop]
    simpa using hL

end CoreLib.JetTheory.Jet

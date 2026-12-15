import Arithmetic.ExplicitBounds.SubspaceTheorem.OneVariableDef
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem map_eq_map_comp2 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : WittPt p ι A) : WittPt.map g (WittPt.map f z) = WittPt.map (g.comp f) z := by
  funext l
  ext j
  simp only [WittPt.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem map_genPt_dep_eq_genPt_dep {A B : Type} [CommRing A] [CommRing B] (f : Alg A dep →+* Alg B dep)
    (hf : ∀ v, f (X v) = X v) : WittPt.map f (genPt p dep A) = genPt p dep B := by
  funext l
  ext1 j
  rw [WittPt.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [NSEq13.genPt_dep_coeff_eq hj, NSEq13.genPt_dep_coeff_eq hj, hf]
  · simp [genPt, hj]

private theorem dep_map_ringHom_alg (x : WittPt p ι S) (I : Mon dep) (Q : Alg K dep) :
    (ev K dep (WittPt.map (C : S →+* Alg S dep) x + genPt p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (field42 p dep K Q) =
      ev K dep (WittPt.map (C : S →+* Alg S dep) x + genPt p dep S) Q := by
    rw [field42, eq_map_ringHom, WittPt.map_add_eq_map, map_eq_map_comp2,
      map_genPt_dep_eq_genPt_dep (A := Alg K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (eq152 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
    rw [WittPt.map, WittPt.map, WittVector.map_coeff, WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq hj]
    exact (map_C _ _).trans (congrArg C (eq_one_coeff_one x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def eqOrEq : WittPt p (Fin N) (Alg S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then genPt p (fun _ : Fin N => m + 1) S l else 0

private def mapMapAlgHomToAlgHom (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) S)) :
    WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg S fun _ : Fin N => m + 1)) :=
  WittPt.map ((mapAlgHom (IsScalarTower.toAlgHom K S (Alg S fun _ : Fin N => m + 1)) :
      MvPolynomial (VarT fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg S fun _ : Fin N => m + 1)) : _ →+* _) z +
    WittPt.map ((IsScalarTower.toAlgHom K (Alg S fun _ : Fin N => m + 1)
      (MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg S fun _ : Fin N => m + 1)) :
      (Alg S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (eqOrEq p S m j₁ j₂)

private def mapRingHomAlg (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (Alg S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* Alg S fun _ : Fin N => m + 1) (u
      i) + eqOrEq p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem weightOne_filter_eq_gt (a : Mon fun _ : Fin N => m + 1) :
    weightOneEqVariable m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = weightOneEqVariable m j₁ j₂ p a :=
        by
  have h0 : weightOneEqVariable m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [weightOneEqVariable, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v fn94 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at fn94
    rw [oneEqOr, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold weightOneEqVariable at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem eq_zero50 {f : Mon fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : weightOneEqVariable m j₁ j₂ p f = 0) : f = 0 := by
  rw [weightOneEqVariable, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra h6
  obtain ⟨v, fn94⟩ := Finsupp.ne_iff.1 h6
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 fn94
  have h := h0 v hmem
  rw [oneEqOr, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact fn94 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem fin_eq_gt_add {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) S))
    (hz : ∀ v : VarT (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : Mon fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * weightOneEqVariable m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v fn94
    rw [hz v (ha v fn94).1 (ha v fn94).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, weightOneEqVariable, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v fn94 => ?_
  rw [oneEqOr, if_neg (not_or.2 (ha v fn94)), smul_eq_mul]
  ring

private theorem aevalEq_monomial_one_eq_monomial_one (a : Mon fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    aevalEqGtOneEq m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [aevalEqGtOneEq, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v fn94 => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v fn94).1, if_neg (ha v fn94).2]

private theorem aevalEq_monomial_one_eq {S : Type} [CommRing S] [Algebra K S] (h6 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : Mon fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : Alg K fun _ : Fin 2 => m + 1, aevalEqGtOneEq m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : VarT fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [aevalEqGtOneEq, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v fn94 => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v fn94)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v fn94 => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (eq_one_coeff_one u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v fn94; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => h6 (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem fin_eq_gt_add_one_coeff_eq {S : Type} [CommRing S] [Algebra K S] (h6 : j₁ ≠ j₂)
    (P : Alg K fun _ : Fin N => m + 1) (b : Mon fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (h8 : ∀ a ∈ P.support, weightOneEqVariable m j₁ j₂ p b ≤ weightOneEqVariable m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : VarT (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * weightOneEqVariable m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (coeffTwoDef m j₁ j₂
          K b P) := by
  rw [coeffTwoDef]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h9 : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h9, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v fn94
    rw [Finsupp.support_filter, Finset.mem_filter] at fn94
    exact fn94.2
  have h10 : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v fn94
    rw [Finsupp.support_filter, Finset.mem_filter] at fn94
    exact fn94.2
  obtain ⟨q, x2, x3⟩ := aevalEq_monomial_one_eq (K := K) h6 u z h1 h2 _ h10
  have hw : weightOneEqVariable m j₁ j₂ p b ≤ weightOneEqVariable m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [weightOne_filter_eq_gt]
    exact h8 α hα
  rw [hsplit, map_mul, map_mul, fin_eq_gt_add t z hz _ hout, aevalEq_monomial_one_eq_monomial_one _
      hout, x2,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine eq_zero50 (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v fn94 => hb v (Finsupp.support_tsub fn94)) ?_
      have h4 : weightOneEqVariable m j₁ j₂ p b = weightOneEqVariable m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          weightOneEqVariable m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (oneEqOr m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, x3]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem eqOr_one_coeff_one {S : Type} [CommRing S] (v : VarT fun _ : Fin N => m + 1) :
    (eqOrEq p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [eqOrEq]
  split_ifs
  · exact NSEq13.genPt_one_coeff_one_eq v
  · exact WittVector.zero_coeff _ _ _

private theorem fin_eq_gt_add_one_eqOr_monomial {S : Type} [CommRing S] [Algebra K S]
    (J : Mon fun _ : Fin N => m + 1) (I : Mon fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (eqOrEq p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) =
      if J = Finsupp.mapDomain (oneVariableDef m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [eqOr_one_coeff_one]
  by_cases tendstoAtTop : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (VarT fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v fn94 => by rw [if_pos (tendstoAtTop v fn94)]
    rw [e, coeff_monomial]
  · push_neg at tendstoAtTop
    obtain ⟨v, fn94, hv'⟩ := tendstoAtTop
    have hrange : v ∉ Set.range (oneVariableDef m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (VarT fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero fn94 (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 fn94)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 fn94 (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem injective_oneVariable (h6 : j₁ ≠ j₂) :
    Function.Injective (oneVariableDef m j₁ j₂ : VarT (fun _ : Fin 2 => m + 1) → VarT fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [oneVariableDef, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact h6 e | exact h6 e.symm
  exact key _ _ h'.1

private theorem fin_eq_gt_add_one_mapMap_coeff {S : Type} [CommRing S] [Algebra K S]
    (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) S)) (P : Alg K fun _ : Fin N => m +
        1)
    (b : Mon fun _ : Fin N => m + 1) (I : Mon fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (mapMapAlgHomToAlgHom p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (VarT fun _ : Fin N => m + 1) S) (c : Alg S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (Alg S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (Alg S fun _ : Fin N => m + 1)
          (MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [mapMapAlgHomToAlgHom, mul_mul _ _ P (s := insert (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) (field42 p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← eq_map_ringHom, ← eq_map_ringHom, key, fin_eq_gt_add_one_eqOr_monomial, if_pos rfl, mul_one]
  · intro J _ tendstoAtTop
    rw [← eq_map_ringHom, ← eq_map_ringHom, key, fin_eq_gt_add_one_eqOr_monomial, if_neg tendstoAtTop, mul_zero]

private theorem fin_eq_gt_add_one_mapRing_coeff {S : Type} [CommRing S] [Algebra K S] (h6 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : Mon fun _ : Fin 2 => m + 1) (Q : Alg K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (mapRingHomAlg p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← dep_map_ringHom_alg u I Q, ← coeff_rename_mapDomain _ (injective_oneVariable h6)]
  refine congrArg (fun F : Alg S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (oneVariableDef
      m j₁ j₂) I)) ?_
  have h := eq_map_ringHom ((rename (oneVariableDef m j₁ j₂)).restrictScalars K :
    (Alg S fun _ : Fin 2 => m + 1) →ₐ[K] Alg S fun _ : Fin N => m + 1)
    (WittPt.map (C : S →+* Alg S fun _ : Fin 2 => m + 1) u + genPt p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (eq152 (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := Alg S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [mapRingHomAlg, WittPt.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun k hk => ?_
    have hσ : eqOrEq p S m j₁ j₂ (![j₁, j₂] i) = genPt p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [eqOrEq]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      NSEq13.genPt_dep_coeff_eq (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem map_constantCoeff_mapMap_eq {S : Type} [CommRing S] [Algebra K S]
    (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (mapMapAlgHomToAlgHom p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* Alg S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        eqOrEq p S m j₁ j₂ l := by
  simp only [mapMapAlgHomToAlgHom, Pi.add_apply, WittPt.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem mapMap_one_coeff_one {S : Type} [CommRing S] [Algebra K S]
    (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : VarT (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : VarT fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (mapMapAlgHomToAlgHom p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : Alg S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : eqOrEq p S m j₁ j₂ v.1.1 = 0 := by
    simp only [eqOrEq]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [mapMapAlgHomToAlgHom, Pi.add_apply, WittPt.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem factPrime57 : FactPrimeFieldCommRingAlgebra := by
  intro p _ K _ S _ _ N m j₁ j₂ h6 P b hb h8 u t z h9 hz2 hz I
  have h10 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := fin_eq_gt_add_one_coeff_eq (S := Alg S fun _ : Fin N => m + 1) h6 P b hb h8
    (mapRingHomAlg p S m j₁ j₂ u) (C t) (mapMapAlgHomToAlgHom p K S m j₁ j₂ z)
    (by rw [map_constantCoeff_mapMap_eq, h9]; simp [mapRingHomAlg])
    (by rw [map_constantCoeff_mapMap_eq, h10]; simp [mapRingHomAlg])
    (fun v h1 h2 => mapMap_one_coeff_one z t hz v h1 h2)
  rw [← fin_eq_gt_add_one_mapMap_coeff z P b I, hE, ← map_pow, coeff_C_mul, fin_eq_gt_add_one_mapRing_coeff h6 u I]

end ExplicitBounds2.SubspaceTheorem2

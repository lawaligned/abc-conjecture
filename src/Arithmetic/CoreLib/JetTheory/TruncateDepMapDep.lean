module
public import Arithmetic.CoreLib.JetTheory.Jet.Basic
import Arithmetic.CoreLib.JetTheory.EqCarrierEq
import Arithmetic.CoreLib.JetTheory.SubMulCoeffSingleOne

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem eq_one_coeff_one (z : WittPt p ι S) (v : VarT dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem eq152 {z z' : WittPt p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [eq_one_coeff_one, eq_one_coeff_one]
  exact NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 (h v.1.1) v.1.2 v.2

theorem eq_map_ringHom (φ : S →ₐ[K] S') (z : WittPt p ι S) (Q : Alg K dep) :
    φ (ev K dep z Q) = ev K dep (WittPt.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (WittPt.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, eq_one_coeff_one, eq_one_coeff_one, WittPt.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem WittPt.map_add_eq_map (f : S →+* S') (x y : WittPt p ι S) : WittPt.map f (x + y) = WittPt.map f x + WittPt.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem WittPt.map_intPt_eq_intPt (f : S →+* S') (z : ι → ℤ) : WittPt.map f (intPt p S z) = intPt p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem truncate_dep_map_dep (z : WittPt p ι S) (l : ι) :
    WittVector.truncate (dep l) (WittPt.map (ev K dep z : Alg K dep →+* S) (genPt p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [WittPt.map, WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq hj]
  exact eq_one_coeff_one z _

theorem genPt_eq (Q : Alg K dep) : ev K dep (genPt p dep K) Q = Q := by
  have : ev K dep (genPt p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [eq_one_coeff_one, NSEq13.genPt_one_coeff_one_eq]
    rfl
  exact DFunLike.congr_fun this Q

theorem zero_eq5 (Q : Alg K dep) : ev K dep (0 : WittPt p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : WittPt p ι K) = aeval (0 : VarT dep → K) := by
    refine algHom_ext fun v => ?_
    rw [eq_one_coeff_one, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem truncate_intPt_eq_truncate [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (intPt p S z l) = WittVector.truncate n (intPt p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : intPt p S z' l = intPt p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [intPt, intPt, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem intPt_coeff_zero_eq (z : ι → ℤ) (l : ι) : (intPt p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem eq_field_dep_coeff (I : Mon dep) (Q : Alg K dep) : D p K I Q = (field42 p dep K Q).coeff I := rfl

private theorem WittPt.map_eq_map_mul {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : WittPt p ι A) : WittPt.map g (WittPt.map f z) = WittPt.map (g.comp f) z := by
  funext l
  ext j
  simp only [WittPt.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem WittPt.map_zero_wittPt_eq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    WittPt.map f (0 : WittPt p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem map_genPt_dep_eq_genPt_dep {A B : Type} [CommRing A] [CommRing B] (f : Alg A dep →+* Alg B dep)
    (hf : ∀ v, f (X v) = X v) : WittPt.map f (genPt p dep A) = genPt p dep B := by
  funext l
  ext1 j
  rw [WittPt.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [NSEq13.genPt_dep_coeff_eq hj, NSEq13.genPt_dep_coeff_eq hj, hf]
  · simp [genPt, hj]

omit [Fact p.Prime] in
private theorem dep_genPt_dep_eq (Q : Alg K dep) :
    ev K dep (genPt p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (genPt p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [eq_one_coeff_one, NSEq13.genPt_one_coeff_one_eq, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def paired (x η : WittPt p ι S) : Alg (Alg K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem paired_dep_field_dep (x η : WittPt p ι S) (Q : Alg K dep) :
    paired dep K x η (field42 p dep K Q) = ev K dep (x + η) Q := by
  rw [field42, eq_map_ringHom, WittPt.map_add_eq_map, WittPt.map_eq_map_mul]
  refine DFunLike.congr_fun (eq152 fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, paired, aevalTower_comp_C, truncate_dep_map_dep]
  congr 1
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [WittPt.map, WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem paired_dep_monomial_eq (x η : WittPt p ι S) (I : Mon dep) (R : Alg K dep) :
    paired dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, paired, aevalTower_C]
  simp only [map_pow, aevalTower_X, eq_one_coeff_one]

omit [Fact p.Prime] in
private theorem paired_dep_eq_sum (x η : WittPt p ι S) {G : Alg (Alg K dep) dep} {s : Finset (Mon dep)} (hs : G.support ⊆ s) :
    paired dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => paired_dep_monomial_eq x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem mul_mul (x η : WittPt p ι S) (Q : Alg K dep) {s : Finset (Mon dep)} (hs : (field42 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← paired_dep_field_dep, paired_dep_eq_sum x η hs]
  rfl

private theorem map_ringHom_alg_add_genPt (x : WittPt p ι S) (I : Mon dep) (Q : Alg K dep) :
    (ev K dep (WittPt.map (C : S →+* Alg S dep) x + genPt p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (field42 p dep K Q) =
      ev K dep (WittPt.map (C : S →+* Alg S dep) x + genPt p dep S) Q := by
    rw [field42, eq_map_ringHom, WittPt.map_add_eq_map, WittPt.map_eq_map_mul,
      map_genPt_dep_eq_genPt_dep (A := Alg K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (eq152 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
    rw [WittPt.map, WittPt.map, WittVector.map_coeff, WittVector.map_coeff, NSEq13.genPt_dep_coeff_eq hj]
    exact (map_C _ _).trans (congrArg C (eq_one_coeff_one x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem zero_eq8 : D p K (0 : Mon dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (paired dep K (genPt p dep K) 0 : Alg (Alg K dep) dep →+* Alg K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, paired, aevalTower_C, genPt_eq, constantCoeff_C]
    · rw [RingHom.coe_coe, paired, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := paired_dep_field_dep (genPt p dep K) 0 Q
  rw [add_zero, genPt_eq, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constantCoeff_eq_coeff (I : Mon dep) (Q : Alg K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← zero_eq5 (p := p), ← map_ringHom_alg_add_genPt, WittPt.map_zero_wittPt_eq, zero_add, genPt_eq]

theorem mul_eq_sum_mem2 [DecidableEq ι] (I : Mon dep) (Q R : Alg K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [eq_field_dep_coeff, map_mul, coeff_mul]
  rfl

theorem pdeg_eq_pdeg_add2 [DecidableEq ι] {I a : Mon dep} {Q : Alg K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, pdeg p b = pdeg p a + pdeg p I := by
  exact NSEq13.pdeg_eq_pdeg_add ha

theorem mon_abs_pdeg_finite [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : Mon dep | pdeg p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : VarT dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : VarT dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem eq_sum_mem_monomial (I J : Mon dep) (Q : Alg K dep) {s : Finset (Mon dep)} (hs : (field42 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : Alg K dep, ev K dep (WittPt.map (C : Alg (Alg K dep) dep →+* Alg (Alg (Alg K dep) dep) dep)
      (WittPt.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K))) R = C (C R) := fun R => by
    rw [WittPt.map_eq_map_mul]
    have h := eq_map_ringHom (IsScalarTower.toAlgHom K (Alg K dep) (Alg (Alg (Alg K dep) dep) dep)) (genPt p dep K) R
    rw [genPt_eq] at h
    exact h.symm
  rw [eq_field_dep_coeff I, field42, ← map_ringHom_alg_add_genPt, WittPt.map_add_eq_map, add_assoc, mul_mul _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, map_ringHom_alg_add_genPt, dep_genPt_dep_eq, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeff_eq_coeff5 (I J : Mon dep) (R : Alg K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : Alg K dep, ev K dep (WittPt.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K)) T = C T := fun T => by
    have h := eq_map_ringHom (IsScalarTower.toAlgHom K (Alg K dep) (Alg (Alg K dep) dep)) (genPt p dep K) T
    rw [genPt_eq] at h
    exact h.symm
  rw [eq_field_dep_coeff J, field42, add_comm, mul_mul _ _ R (s := insert I (field42 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, dep_genPt_dep_eq, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, dep_genPt_dep_eq, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem mul_eq_sum_mem_monAbs_eq_pdeg [Finite ι] [DecidableEq ι] (I J : Mon dep) :
    D p K I * D p K J =
      ∑ L ∈ (mon_abs_pdeg_finite (p := p) (pdeg p I + pdeg p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    eq_sum_mem_monomial I J Q (s := (mon_abs_pdeg_finite (p := p) (pdeg p I + pdeg p J)).toFinset ∪ (field42 p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := pdeg_eq_pdeg_add2 (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem commute4 (I J : Mon dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, eq_sum_mem_monomial I J Q subset_rfl, eq_sum_mem_monomial J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff_eq_coeff5]

theorem map_eq_map9 {A : Type} [CommRing A] (f : K →+* A) (I : Mon dep) (Q : Alg K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := map_ringHom_alg_add_genPt (genPt p dep A) I Q
  rw [dep_genPt_dep_eq] at h
  refine Eq.trans ?_ h
  rw [eq_field_dep_coeff, field42, ev, ev]
  exact congrArg (fun G : Alg (Alg A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem dep_translate_dep_eq (y : WittPt p ι K) (x : WittPt p ι S) (Q : Alg K dep) :
    ev K dep x (translate dep K y Q) = ev K dep (WittPt.map (algebraMap K S) y + x) Q := by
  rw [translate, eq_map_ringHom, WittPt.map_add_eq_map, WittPt.map_eq_map_mul]
  refine DFunLike.congr_fun (eq152 fun l => ?_) Q
  have hC : (ev K dep x : Alg K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_dep_map_dep, hC]

theorem translate_dep_zero_wittPt : translate dep K (0 : WittPt p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [translate, WittPt.map_zero_wittPt_eq, zero_add, genPt_eq]
  rfl

theorem translate_dep_add_eq (y y' : WittPt p ι K) (Q : Alg K dep) : translate dep K (y + y') Q = translate dep K y (translate dep K y' Q) := by
  conv_rhs => rw [translate, dep_translate_dep_eq]
  rw [translate, WittPt.map_add_eq_map, add_comm (WittPt.map _ y), add_assoc]
  rfl

theorem translate_dep_eq_translate {y y' : WittPt p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translate dep K y = translate dep K y' := by
  refine eq152 fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_
  rw [WittPt.map, WittPt.map, WittVector.map_coeff, WittVector.map_coeff, NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.1 (h l) j hj]

theorem translate_dep_coeff_eq (y : WittPt p ι K) (I : Mon dep) (Q : Alg K dep) :
    (translate dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact map_ringHom_alg_add_genPt y I Q

theorem translate_dep_eq_translate_dep (y : WittPt p ι K) (I : Mon dep) (Q : Alg K dep) :
    translate dep K y (D p K I Q) = D p K I (translate dep K y Q) := by
  rw [eq_field_dep_coeff I (translate dep K y Q), field42, dep_translate_dep_eq, translate, ← map_ringHom_alg_add_genPt, WittPt.map_add_eq_map, WittPt.map_eq_map_mul, add_assoc]
  rfl

theorem pdeg_pdeg_mem [DecidableEq ι] {y : WittPt p ι K} {a : Mon dep} {Q : Alg K dep} (ha : a ∈ (translate dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, pdeg p a l ≤ pdeg p b l) ∧ ∀ l, y l = 0 → pdeg p a l = pdeg p b l := by
  rw [mem_support_iff, translate_dep_coeff_eq, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := pdeg_eq_pdeg_add2 hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : pdeg p c l = 0 := by
    rw [pdeg, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v fn94 => ?_
    have h8 : v.1.1 ≠ l := by
      rintro rfl
      refine h6 ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero fn94, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 fn94)]
    simp [h8]
  rw [e, Pi.add_apply, h0, zero_add]

theorem eq_imp_single_one [DecidableEq ι] (v u : VarT dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : VarT dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [eq_field_dep_coeff, NSEq13.field_dep_coeff_single]
  refine ⟨?_, fun h => ?_, add_mem ?_ (NSEq13.subMul_coeff_mem_supported u _)⟩
  · rintro rfl
    rw [NSEq13.subMul_coeff_single_one fun h => lt_irrefl _ h.2]
    simp
  · have h6 : u ≠ v := by
      rintro rfl
      simp at h
    rw [NSEq13.subMul_coeff_single_one fun fn94 => h.elim (fun h => h fn94.1.symm) fun h => lt_asymm h fn94.2]
    simp [h6]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem single_one_mul_eq_single_one_mul [DecidableEq ι] (v : VarT dep) (Q R : Alg K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [mul_eq_sum_mem2, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [zero_eq8, add_comm]

theorem single_one_eq_sum [Finite ι] [DecidableEq ι] (v : VarT dep) (Q : Alg K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : VarT dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : Mon dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [eq_field_dep_coeff, algHom_C]
    change (C (C c) : Alg (Alg K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [single_one_mul_eq_single_one_mul, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : VarT dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem pderiv_eq_zero4 [Finite ι] [DecidableEq ι] {l : ι} {Q : Alg K dep}
    (h : ∀ v : VarT dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : VarT dep) (fn94 : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := single_one_eq_sum (p := p) v Q
    rw [h v fn94, Finset.sum_eq_single v, (eq_imp_single_one v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(eq_imp_single_one v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans fn94
        have h8 : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (NSEq13.eq235 hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end CoreLib.JetTheory.Jet

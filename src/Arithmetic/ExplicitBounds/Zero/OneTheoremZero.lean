import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.NSAlgAlgEq.FactPrime

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.PredImpFintypeMvImpFintypeMv
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.ModP (Fbar)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem mem_wtLE_dep {x y : ℝ} (h : x ≤ y) {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K 1 x) :
    Q ∈ wtLE p dep K 1 y :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

theorem alg_dep_mem_wtLE_dep (r : K) : (C r : Alg K dep) ∈ wtLE p dep K 1 0 :=
  mem_wtLE_dep_iff.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [wdeg]

theorem one_alg_mem_wtLE_zero : (1 : Alg K dep) ∈ wtLE p dep K 1 0 := by
  simpa using alg_dep_mem_wtLE_dep (p := p) (dep := dep) (1 : K)

theorem alg_mem_wtLE (v : VarT dep) : (X v : Alg K dep) ∈ wtLE p dep K 1 (varWt p v) :=
  mem_wtLE_dep_iff.2 fun a ha => by
    have e : (X v : Alg K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [wdeg, Finsupp.weight_apply]

theorem prod_mem_pow_mem_wtLE_one {κ : Type} (s : Finset κ) (x : κ → Alg K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ wtLE p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ wtLE p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_alg_mem_wtLE_zero (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_wtLE_dep_mul {ι' : Type} {arg9 : ι' → ℕ} (x : VarT dep → Alg K arg9)
    (hx : ∀ v, x v ∈ wtLE p arg9 K 1 (varWt p v)) {β : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K 1 β) :
    aeval x Q ∈ wtLE p arg9 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mul_mem_wtLE_dep_add (alg_dep_mem_wtLE_dep (p := p) (dep := arg9) (Q.coeff a))
    (prod_mem_pow_mem_wtLE_one a.support x (fun v => a v) (fun v => varWt p v) fun v _ => hx v)
  refine mem_wtLE_dep ?_ h1
  have h2 := mem_wtLE_dep_iff.1 hQ a ha
  simpa [wdeg, Finsupp.weight_apply, Finsupp.sum] using h2

theorem eval₂_castRingHom_mem_wtLE {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → Alg K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ wtLE p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ wtLE p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (Alg K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mul_mem_wtLE_dep_add (alg_dep_mem_wtLE_dep (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prod_mem_pow_mem_wtLE_one a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine mem_wtLE_dep ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem mul_coeff_mem_wtLE {c c' : ℝ} {f g : Polynomial (Alg K dep)}
    (hf : ∀ k, f.coeff k ∈ wtLE p dep K 1 c) (hg : ∀ k, g.coeff k ∈ wtLE p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ wtLE p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_wtLE_dep_add (hf _) (hg _)

theorem prod_mem_coeff_mem {κ : Type} (s : Finset κ) (f : κ → Polynomial (Alg K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ wtLE p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ wtLE p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact one_alg_mem_wtLE_zero
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine mem_wtLE_dep (le_of_eq (by push_cast; ring)) (mul_coeff_mem_wtLE (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem coeff_mem_wtLE_dep {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (Alg K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ wtLE p dep K 1 c) : ∀ k, A.det.coeff k ∈ wtLE p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := prod_mem_coeff_mem Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem coeff_mem_wtLE_dep_one_mul {m : ℕ} (M : Matrix (Fin m) (Fin m) (Alg K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ wtLE p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ wtLE p dep K 1 (m * c) :=
  coeff_mem_wtLE_dep M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact mem_wtLE_dep hc one_alg_mem_wtLE_zero
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def zeroDefZero {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : VarT fun _ : ι => n := ⟨(i, 0), hn⟩

def oneTheoremZero {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : VarT fun _ : ι => n) : VarT fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem varWt_zeroDef_eq_div {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    varWt p (zeroDefZero hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [varWt, zeroDefZero]

theorem varWt_oneTheorem_eq_varWt {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : VarT fun _ : ι => n) :
    varWt p (oneTheoremZero f u) = varWt p u := by
  simp [varWt, oneTheoremZero]

theorem aeval_mulVec_eq_eval {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)

theorem field_coeff_zero_eq {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (field3 c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (field3 c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [field3, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem field_eq_gt_eq_gt_eq_field {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : field3
        (fun g => f (c g)) (fun i => f (x i)) P = f (field3 c x
        P) := by
  rw [field3, field3, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem field_eq_gt_eq2 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    field8
        (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (field8 c x Θ a) := by
  rw [field8, field8, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (field_eq_gt_eq_gt_eq_field f c x)

theorem memAeval_eq_gt2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : MemAevalEq I c) : MemAevalEq I
        fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem isUnit_eq_gt_eq {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v) :
    NSAlgAlgEq.IsUnitFieldAnd 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [field_eq_gt_eq_gt_eq_field]; exact h1.map f, by rw [field_eq_gt_eq2, h2, map_zero],
    fun g => by rw [field_eq_gt_eq_gt_eq_field, field_eq_gt_eq2, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (Fbar p))

def fn146 : MvPolynomial (γ ⊕ Fin s) ℤ →+* Alg (Fbar p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (zeroDefZero hn
      i))

variable {p n hn c}

theorem eq_gt_eq_eq {S : Type} [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (Fbar p) (fun _ : Fin s => n) T (fn146 p n hn c P) =
      (field3 (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T P).coeff 0 := by
  rw [field_coeff_zero_eq]
  have h : (ev (Fbar p) (fun _ : Fin s => n) T).toRingHom.comp (fn146 p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (Fbar p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [fn146, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact eq_one_coeff_one T _
  exact DFunLike.congr_fun h P

theorem map_fbar_fin_eq {S : Type} [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (fn146 p n hn c)).map (ev (Fbar p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (field8
          (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (Fbar p) (fun _ : Fin s => n) T).toRingHom.comp (fn146 p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (field3 (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact eq_gt_eq_eq T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, field8, ←
      WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n)
  (c : γ → WittVector p (Fbar p))

def mapAlgebraMap : Polynomial (Localization.Away (fn146 p n hn c 𝓜.dl)) :=
  (𝓜.W.map (fn146 p n hn c)).map (algebraMap _ _)

theorem mapAlgebra_monic : (mapAlgebraMap 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem isUnit_eq_gt_map_algebraMap_fbar_and {I : Ideal (MvPolynomial γ ℤ)} (hM : CommRingImpFin 𝓜 I) (hc :
    MemAevalEq
    I c) :
    ∃ (w1 : WittPt p (Fin s) (AdjoinRoot (mapAlgebraMap 𝓜 hn c)))
      (w2 : WittVector p (AdjoinRoot (mapAlgebraMap 𝓜 hn c))) (w3 : WittPt p Φ (AdjoinRoot
               (mapAlgebraMap 𝓜 hn c))),
      NSAlgAlgEq.IsUnitFieldAnd 𝓜
          (fun g => WittVector.map (algebraMap (Fbar p) _) (c g)) w1 w2 w3 ∧
      (∀ P, ev (Fbar p) (fun _ : Fin s => n) w1 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (fn146 p n hn c 𝓜.dl)) P)) ∧
      w2.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (mapAlgebraMap 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (mapAlgebraMap 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (mapAlgebraMap 𝓜 hn c)
  set δ := fn146 p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (Fbar p) A).injective p
  let ι : (Alg (Fbar p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let w1 : WittPt p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have h6 : ∀ P, ev (Fbar p) (fun _ : Fin s => n) w1 P =
      algebraMap _ A (algebraMap (Alg (Fbar p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (Fbar p) (fun _ : Fin s => n) w1 = (IsScalarTower.toAlgHom (Fbar p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (Fbar p) (Alg (Fbar p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [eq_one_coeff_one]
      simp [w1, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (Fbar p) A) (c g)
  have hc' : MemAevalEq I c' := memAeval_eq_gt2 (WittVector.map (algebraMap (Fbar p) A)) hc
  have hc0 : MemAevalEq I fun g => cc (c' g) := memAeval_eq_gt2 cc hc'
  set D := field3 c' w1 𝓜.dl with hD
  have h9 : IsUnit (cc D) := by
    have h := eq_gt_eq_eq (hn := hn) (c := c) w1 𝓜.dl
    rw [h6] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have h10 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have h11 : cc (field8 c' w1 θ 𝓜.W) = 0 := by
    have h := map_fbar_fin_eq 𝓜 (hn := hn) (c := c) w1 θ
    have h8 : (ev (Fbar p) (fun _ : Fin s => n) w1).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext h6
    rw [h8, ← Polynomial.map_map, h10] at h
    rw [show cc (field8 c' w1 θ 𝓜.W) = (field8 c' w1 θ 𝓜.W).coeff 0 from
        rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (mapAlgebraMap 𝓜 hn c)
  have hW' : IsUnit (cc (field8 c' w1 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := h9
    have h14 := hM A (fun g => cc (c' g)) (fun i => cc (w1 i)) (cc θ)
      (fun f => field8 (fun g => cc (c' g)) (fun i => cc (w1 i)) (cc θ)
          (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [field_eq_gt_eq_gt_eq_field, ← hu]; exact u.isUnit) (by rw [field_eq_gt_eq2, h11])
      (fun f => by rw [field_eq_gt_eq_gt_eq_field, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← field_eq_gt_eq2]
    exact h14.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (field3 c' w1)
  obtain ⟨w2, h15, h16⟩ := NSAlgAlgEq.factPrime81 p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact h11)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have h17 : IsUnit (D.coeff 0) := h9
  obtain ⟨u, hu⟩ := h9
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := NSAlgAlgEq.factPrime81 p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using h17)
  have h18 : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨w1, w2, fun f => y * field8 c' w1 w2 (𝓜.el f),
    ⟨⟨⟨D, y, h18, by rw [mul_comm]; exact h18⟩, rfl⟩,
      (by rw [field8, ← Polynomial.eval_map]; exact h15),
      fun f => by rw [← mul_assoc, h18, one_mul]⟩, h6, ?_⟩
  rw [h16 0 one_pos, h10]

theorem norm_away_ne_zero (hδ : fn146 p n hn c 𝓜.dl ≠ 0)
    (w1 : WittPt p (Fin s) (AdjoinRoot (mapAlgebraMap 𝓜 hn c)))
    (h6 : ∀ P, ev (Fbar p) (fun _ : Fin s => n) w1 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (fn146 p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (mapAlgebraMap 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (Fbar p) Ω] (ψ : AdjoinRoot (mapAlgebraMap 𝓜 hn c) →ₐ[Fbar p]
        Ω),
      Function.Injective (ev (Fbar p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (w1
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (fn146 p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (fn146 p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (mapAlgebra_monic 𝓜 hn c)
  have : Module.Free (Localization.Away (fn146 p n hn c 𝓜.dl)) (AdjoinRoot (mapAlgebraMap 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (fn146 p n hn c 𝓜.dl)) (AdjoinRoot (mapAlgebraMap 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (fn146 p n hn c 𝓜.dl)))
  let Struct50 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (mapAlgebraMap 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (fn146 p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (fn146 p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (fn146 p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := Struct50) y
  rw [hN, map_zero] at hL
  have h9 : ¬ IsUnit (algebraMap (AdjoinRoot (mapAlgebraMap 𝓜 hn c)) Struct50 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (mapAlgebraMap
      𝓜 hn c)) Struct50 y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (Struct50 ⧸ m)
  let ψ : AdjoinRoot (mapAlgebraMap 𝓜 hn c) →+* Ω := (algebraMap (Struct50 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (mapAlgebraMap 𝓜 hn c)) Struct50))
  have h10 : ψ y = 0 := by
    change algebraMap (Struct50 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (mapAlgebraMap 𝓜 hn
        c)) Struct50 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (Fbar p) Ω := (ψ.comp (algebraMap (Fbar p) (AdjoinRoot (mapAlgebraMap 𝓜 hn
      c)))).toAlgebra
  let f3 : AdjoinRoot (mapAlgebraMap 𝓜 hn c) →ₐ[Fbar p] Ω := { ψ with commutes' := fun r => rfl }
  have h8 : ∀ P, ev (Fbar p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (w1 i)) P =
      ψ (algebraMap _ (AdjoinRoot (mapAlgebraMap 𝓜 hn c)) (algebraMap _ (Localization.Away
          (fn146 p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← h6]
    exact (eq_map_ringHom f3 w1 P).symm
  have hinj : Function.Injective (ev (Fbar p) (fun _ : Fin s => n) fun i => WittVector.map ψ (w1 i))
      := by
    have h1 : Function.Injective (algebraMap (Alg (Fbar p) fun _ : Fin s => n) (Localization.Away
        (fn146 p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (fn146 p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (Struct50 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L Struct50))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (mapAlgebraMap 𝓜 hn c)) r) = ((algebraMap (Struct50 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L Struct50))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (fn146 p n hn c 𝓜.dl))
          (AdjoinRoot (mapAlgebraMap 𝓜 hn c)) Struct50,
        ← IsScalarTower.algebraMap_apply (Localization.Away (fn146 p n hn c 𝓜.dl)) L Struct50]
    intro P P' h11
    rw [h8, h8, h4, h4] at h11
    exact h1 (h2 (h3 h11))
  exact hy Ω f3 hinj h10

end Universal

end ExplicitBounds2.NS393.Zero4.PredImpFintypeMvImpFintypeMv

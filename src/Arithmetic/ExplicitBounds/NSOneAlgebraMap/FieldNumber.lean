import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

section Degrees
variable {F : Type} [Field F]

private def MemSupportSum (x : mvPolynomialFinSection F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma memSupport_zero_mvPolynomial2 (d : ℤ) : MemSupportSum (0 : mvPolynomialFinSection F) d := by simp [MemSupportSum]

private lemma MemSupportSum.mono {x : mvPolynomialFinSection F} {d e : ℤ} (h : MemSupportSum x d) (hde : d ≤ e) : MemSupportSum x e :=
  fun m hm => (h m hm).trans hde

private lemma MemSupportSum.add {x y : mvPolynomialFinSection F} {d : ℤ} (hx : MemSupportSum x d) (hy : MemSupportSum y d) : MemSupportSum (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma MemSupportSum.sub6 {x : mvPolynomialFinSection F} {d : ℤ} (hx : MemSupportSum x d) : MemSupportSum (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma memSupport_sum_mem3 {ι : Type*} (s : Finset ι) (f : ι → mvPolynomialFinSection F) {d : ℤ}
    (h : ∀ k ∈ s, MemSupportSum (f k) d) :
    MemSupportSum (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => MemSupportSum x d) (fun _ _ hx hy => hx.add hy) (memSupport_zero_mvPolynomial2 d) h

private lemma MemSupportSum.mul {x y : mvPolynomialFinSection F} {d e : ℤ} (hx : MemSupportSum x d) (hy : MemSupportSum y e) :
    MemSupportSum (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma memSupport_one_mvPolynomial_zero : MemSupportSum (1 : mvPolynomialFinSection F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma memSupport_prod_mem_sum {ι : Type*} (s : Finset ι) (f : ι → mvPolynomialFinSection F) (d : ι → ℤ)
    (h : ∀ k ∈ s, MemSupportSum (f k) (d k)) : MemSupportSum (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memSupport_one_mvPolynomial_zero
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma memSupport3 {x : mvPolynomialFinSection F} {n : ℕ} (h : x.IsHomogeneous n) : MemSupportSum x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma totalDegree_le4 {x : mvPolynomialFinSection F} {n : ℕ} (h : MemSupportSum x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section Sec78
variable {F : Type} [Field F] {n : ℕ}

private lemma memSupport_mvPolynomial_zero2 (c : F) : MemSupportSum (MvPolynomial.C c : mvPolynomialFinSection F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def FinAddMul (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)) : Prop :=
  ∀ i j : Fin n, MemSupportSum (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma finAdd_zero_one_matrix (a : ℕ) : FinAddMul a 0 (1 : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact memSupport_one_mvPolynomial_zero.mono (le_of_eq (by ring))
  · exact memSupport_zero_mvPolynomial2 _

private lemma FinAddMul.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)} (hE : FinAddMul a w E)
    (f3 : FinAddMul a v E') : FinAddMul a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact memSupport_sum_mem3 _ _ fun k _ => ((hE i k).mul (f3 k j)).mono (le_of_eq (by ring))

private lemma FinAddMul.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)} (hE : FinAddMul a w E)
    (k : ℕ) :
    FinAddMul a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using finAdd_zero_one_matrix (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma FinAddMul.smul {a : ℕ} {w v : ℤ} {c : mvPolynomialFinSection F} {E : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)}
    (hc : MemSupportSum c v)
    (hE : FinAddMul a w E) : FinAddMul a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma finAdd_sum_mem {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (mvPolynomialFinSection F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, FinAddMul a w (f k)) : FinAddMul a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact memSupport_sum_mem3 _ _ fun k hk => h k hk i j

private lemma finAdd_aeval {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)} (hE : FinAddMul a a E)
    (H : (mvPolynomialFinSection F)[X])
    (hH : ∀ k, MemSupportSum (H.coeff k) (w - a * k)) : FinAddMul a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine finAdd_sum_mem _ _ fun k _ => ?_
  have := FinAddMul.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma memSupport_det_mul {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (mvPolynomialFinSection F)} (hE : FinAddMul a w E) :
    MemSupportSum E.det (n * w) := by
  rw [Matrix.det_apply]
  refine memSupport_sum_mem3 _ _ fun σ _ => ?_
  have m2 : MemSupportSum (∏ i, E (σ i) i) (n * w) := by
    have := memSupport_prod_mem_sum Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact m2.sub6

private def eqGtPow {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma leftMulMatrix_powerBasis'_basis_root {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        eqGtPow G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma norm_eq_aeval_eqGt {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (eqGtPow G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    leftMulMatrix_powerBasis'_basis_root hG]
  rfl

end Sec78

section Resultant
variable {F : Type} [Field F]

private lemma pow_natDegree_mod_eq {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
      (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma finAdd_eqGt {G : (mvPolynomialFinSection F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        FinAddMul a a (eqGtPow G) := by
  intro i j
  simp only [eqGtPow, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact memSupport_one_mvPolynomial_zero.mono (le_of_eq (by rw [e]; ring))
    · exact memSupport_zero_mvPolynomial2 _
  · have h9 : (j : ℕ) + 1 = G.natDegree := by omega
    rw [h9, pow_natDegree_mod_eq hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (memSupport3 (hom i hi.le)).sub6.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast h9.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma derivative_totalDegree_le_natDegree {G : (mvPolynomialFinSection F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (eq52 G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, MemSupportSum ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : mvPolynomialFinSection F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((memSupport3 (hom (k + 1) hk)).mul (memSupport_mvPolynomial_zero2 _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact memSupport_zero_mvPolynomial2 _
  have := memSupport_det_mul (finAdd_aeval (finAdd_eqGt hG hom) _ hD)
  rw [eq52, norm_eq_aeval_eqGt hG]
  exact totalDegree_le4 (by rw [Nat.cast_mul]; exact this)

private lemma norm_eq_norm_map2 {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [norm_eq_aeval_eqGt hG, norm_eq_aeval_eqGt (hG.map φ), RingHom.map_det]
  have h6 : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr h6
  have h9 : φ.mapMatrix (eqGtPow G) = Matrix.reindex e e (eqGtPow (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, eqGtPow,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have h8 : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [h8, h9, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section Struct21
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers2 Ω]

private lemma eval₂Hom_algebraMap_algebraicNumbers2_comp (C : Struct21 Ω) (i : K →+* AlgebraicNumbers2) (P : mvPolynomialFinSection K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.eqOne4]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma eval₂_eval₂Hom_algebraMap_algebraicNumbers2 (C : Struct21 Ω) (i : K →+* AlgebraicNumbers2) (s : Ω) (P : (mvPolynomialFinSection K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t]) s) =
      (varWt 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (varWt 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [varWt, eval₂_finsetSum, eval₂_monomial]
  have h9 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, h9, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, eval₂Hom_algebraMap_algebraicNumbers2_comp]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma eval₂Hom_comp_one_natDegree (i : K →+* AlgebraicNumbers2) (P : mvPolynomialFinSection K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
      Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end Struct21

theorem fieldNumber51 : FieldNumberFieldRingHom3 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF h9 hs hR
  have : FiniteDimensional AlgebraicNumbers2⟮C.t⟯ Ω := C.finite
  let f3 : mvPolynomialFinSection K →+* AlgebraicNumbers2⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮C.t⟯).comp i) ![1, AdjoinSimple.gen AlgebraicNumbers2 C.t]
  set ψ : mvPolynomialFinSection K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 Ω).comp i) ![1, C.t] with h10
  have hψ : (algebraMap AlgebraicNumbers2⟮C.t⟯ Ω).comp f3 = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [f3, ψ]
    · fin_cases n <;> simp [f3, ψ]
  have h11 : ∀ P : (mvPolynomialFinSection K)[X], aeval s (P.map f3) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : AlgebraicNumbers2⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact h9)
  have hsi : IsIntegral AlgebraicNumbers2⟮C.t⟯ s := .of_finite _ s
  have h14 : G.map f3 = minpoly AlgebraicNumbers2⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map f3)
      (minpoly.dvd _ s (by rw [h11]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : AlgebraicNumbers2⟮C.t⟯[X], Algebra.norm AlgebraicNumbers2⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgebraicNumbers2⟮C.t⟯ s) p) =
      Algebra.norm AlgebraicNumbers2⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgebraicNumbers2⟮C.t⟯ s) ≃ₐ[AlgebraicNumbers2⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (mvPolynomialFinSection K)[X], f3 (eq52 G H) = Algebra.norm AlgebraicNumbers2⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [eq52, norm_eq_norm_map2 f3 hF.monic, h14, hnorm, h11]
  have hd := eval₂_eval₂Hom_algebraMap_algebraicNumbers2 C i s G
  rw [← h10, hs, map_zero] at hd
  have hf : (mulVarWtZero G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [mulVarWtZero, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [h10]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [h10]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← h11, ← derivative_map, h14]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm AlgebraicNumbers2⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : f3 (eq52 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : f3 (eq52 G (mulVarWtZero G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      f3 (eq52 G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : mvPolynomialFinSection K →+* AlgebraicNumbers2[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((f3 P : AlgebraicNumbers2⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap AlgebraicNumbers2⟮C.t⟯ Ω).comp f3 = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K AlgebraicNumbers2 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgebraicNumbers2 := IsAlgClosed.lift
    let f4 : mvPolynomialFinSection (AlgebraicClosure K) →+* AlgebraicNumbers2⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers2 AlgebraicNumbers2⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen AlgebraicNumbers2 C.t]
    have hcomp : f4.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = f3 := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [f4, f3, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [f4, f3]
    have x2 : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map f3) := h14 ▸ minpoly.irreducible hsi
    have key : ∀ P : (mvPolynomialFinSection (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map f4) →
        IsUnit P := by
      intro P hu x3
      have h0 : f4 P.leadingCoeff ≠ 0 := (hu.map f4).ne_zero
      have hP := natDegree_eq_zero_of_isUnit x3
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, x2.leadingCoeff]
      have h8 : G.map f3 = P.map f4 * Q.map f4 := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit h8 with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h x4 x5
    obtain ⟨k, hk⟩ := x4
    obtain ⟨m, hm⟩ := x5
    have h15 := hΔ
    rw [hk, map_mul] at h15
    have oneAddListHeight2_2 : f3 h ≠ 0 := left_ne_zero_of_mul h15
    have h16 : f3 k ≠ 0 := right_ne_zero_of_mul h15
    have h17 : f3 m = f3 k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ oneAddListHeight2_2 this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply h16
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have x6 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, h17]; push_cast; ring)
    have h6 : (ρ k).natDegree ≤ k.totalDegree := eval₂Hom_comp_one_natDegree i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have h18 := derivative_totalDegree_le_natDegree hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => oneAddListHeight2_2 (by rw [h0, map_zero]))
      (fun h0 => h16 (by rw [h0, map_zero])), hF.deg] at h18
    have e : C.finrankAlgebraicNumbers2Def * (a * (C.finrankAlgebraicNumbers2Def - 1)) = a * C.finrankAlgebraicNumbers2Def * (C.finrankAlgebraicNumbers2Def - 1) := by ring
    omega

end ExplicitBounds2.NSOneAlgebraMap

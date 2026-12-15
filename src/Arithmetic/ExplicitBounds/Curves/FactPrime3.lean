import Arithmetic.ExplicitBounds.Curves.DefFieldFact
import Arithmetic.CoreLib.JetTheory.OneVariableImp

noncomputable section
namespace ExplicitBounds2.Curves
open CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory.Jet.NSEq30 (oneVariableImp map_rename_oneVariable_alg rename_oneVariable_mem_wtLE wdeg_mapDomain_oneVariable_eq)
open CoreLib.ModP (Fbar)

private abbrev defRenameOneCommRing (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def renameOneVariableFin (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    Alg K defFieldFact →ₐ[K] Alg K (defRenameOneCommRing d) :=
  rename (oneVariableImp (fun l : Fin 5 => (l, i)) (arg9 := defFieldFact) (dep := defRenameOneCommRing d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem wtLE2 {x y : ℝ} (h : x ≤ y) : wtLE p dep K ω x ≤ wtLE p dep K ω y :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

private theorem one_alg_mem_wtLE_zero : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  simpa using pow_mem_wtLE_dep (Submodule.zero_mem (wtLE p dep K ω 0)) 0

private theorem wtLE_mul_wtLE_le_wtLE (x y : ℝ) :
    wtLE p dep K ω x * wtLE p dep K ω y ≤ wtLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_wtLE_dep_add ha hb

private theorem mul_mem_mul_wtLE_dep_add (A B : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ A * wtLE p dep K ω x) (hQ : Q ∈ B * wtLE p dep K ω y) :
    P * Q ∈ (A * B) * wtLE p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (wtLE_mul_wtLE_le_wtLE x y) h

private theorem mul_mem_mul_wtLE_one (M : Submodule K (Alg K dep)) {x y : ℝ} {P Q : Alg K dep}
    (hP : P ∈ M * wtLE p dep K ω x) (hQ : Q ∈ wtLE p dep K ω y) :
    P * Q ∈ M * wtLE p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (wtLE_mul_wtLE_le_wtLE x y) h

private theorem mem_mul_wtLE_dep4 (M : Submodule K (Alg K dep)) {x y : ℝ} {P : Alg K dep}
    (hP : P ∈ M * wtLE p dep K ω x) (h : x ≤ y) : P ∈ M * wtLE p dep K ω y :=
  mul_le_mul' le_rfl (wtLE2 h) hP

private theorem prod_mem_wtLE_dep_sum_mem {α : Type} (S : Finset α) (f : α → Alg K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ wtLE p dep K ω (c i)) : ∏ i ∈ S, f i ∈ wtLE p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_alg_mem_wtLE_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_wtLE_dep_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem mem_wtLE_dep_eq {c γ : ℝ} (hc : 0 ≤ c) {Q : Alg K dep}
    (hQ : Q ∈ wtLE p dep K ω γ) : Q ∈ wtLE p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  have e : wdeg p (fun l => c * ω l) a = c * wdeg p ω a := by
    simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hQ a ha) hc

private theorem prod_mem_le_wtLE_dep_card_mul {α : Type} (M : Submodule K (Alg K dep))
    (A : α → Submodule K (Alg K dep)) (y : α → Alg K dep) {a b c e β : ℝ} (h8 : e + a ≤ β)
    (h9 : b ≤ β) (h10 : c ≤ β) (hA : ∀ i, A i ≤ wtLE p dep K ω e)
    (hy : ∀ i, y i ∈ A i * wtLE p dep K ω a ⊔ M * wtLE p dep K ω b)
    (hc : ∀ i, y i ∈ wtLE p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ wtLE p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * wtLE p dep K ω (S.card * a) ⊔
      M * wtLE p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_alg_mem_wtLE_zero
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (one_alg_mem_wtLE_zero (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨x2, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      wtLE2 (by push_cast; linarith) (mul_mem_wtLE_dep_add (hA j hx) (x2 hz)), ?_⟩
    obtain ⟨x1, hx1, field104, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨oneLe2, hy1, y2, hy2, h11⟩ := Submodule.mem_sup.1 (hy j)
    have h14 : x1 ∈ wtLE p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v fn94 => mul_mem_wtLE_dep_add (x2 hu) fn94) hx1
    have e1 : y j * (x1 + field104) = oneLe2 * x1 + y2 * x1 + field104 * y j := by rw [← h11]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_dep_add _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_one M hy2 h14)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h8 hn])
    · exact mem_mul_wtLE_dep4 _ (mul_mem_mul_wtLE_one M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {arg9 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem eq_gt_eq_dep_comp_rename_oneVariable (φ : κ → ι) (h : ∀ k, arg9 k = dep (φ k)) (z : WittPt p ι S) :
    ev K arg9 (fun k => z (φ k)) = (ev K dep z).comp (rename (oneVariableImp φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, eq_one_coeff_one, eq_one_coeff_one]
  rfl

private theorem rename_mem_wtGE (φ : κ → ι) (h : ∀ k, arg9 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : Alg K arg9} (hQ : Q ∈ wtGE p arg9 K (fun k => ω (φ k)) γ) :
    rename (oneVariableImp φ h) Q ∈ wtGE p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ wdeg p ω _
  rw [wdeg_mapDomain_oneVariable_eq]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem eval₂RenameZeroSubMul_map_eq_map2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    eval₂RenameZeroSubMul (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (eval₂RenameZeroSubMul G m0 q) := by
  fin_cases q
  · simp only [eval₂RenameZeroSubMul, eval₂RenameZero, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [eval₂RenameZeroSubMul]

private theorem map_eq_renameOne_alg (i : Fin d) :
    (WittVector.map (p := p) (renameOneVariableFin K i : Alg K defFieldFact →+* Alg K (defRenameOneCommRing d))).comp
      (WittVector.map (p := p) (C : K →+* Alg K defFieldFact)) =
      WittVector.map (p := p) (C : K →+* Alg K (defRenameOneCommRing d)) := by
  ext x j
  simp [WittVector.map_coeff, renameOneVariableFin]

variable {R : Type} [CommRing R]

private def eval₂MapGenPtEval₂RenameZeroSubMulMap (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    WittPt p (Fin 2) (Alg K defFieldFact) :=
  fun q => eval₂ (WittVector.map C) (genPt p defFieldFact K)
    (eval₂RenameZeroSubMul (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def eval₂MapComp (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    WittPt p (Fin 2 × Fin d) (Alg K (defRenameOneCommRing d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => genPt p (defRenameOneCommRing d) K (l, q.2))
    (eval₂RenameZeroSubMul G m0 q.1)

private theorem map_renameOne_alg_defField (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    WittPt.map (renameOneVariableFin K i : Alg K defFieldFact →+* Alg K (defRenameOneCommRing d))
      (eval₂MapGenPtEval₂RenameZeroSubMulMap σ G m0 i) = fun j => eval₂MapComp σ G m0 (j, i) := by
  funext j
  simp only [WittPt.map, eval₂MapGenPtEval₂RenameZeroSubMulMap, eval₂MapComp]
  rw [eval₂RenameZeroSubMul_map_eq_map2, eval₂_comp_left, eval₂_map, map_eq_renameOne_alg]
  congr 1
  funext l
  exact map_rename_oneVariable_alg (φ := fun l : Fin 5 => (l, i)) (arg9 := defFieldFact)
    (dep := defRenameOneCommRing d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem defRename_renameOne_eq_defField (w : WittPt p (Fin 5 × Fin d) K) (i : Fin d) (P : Alg K defFieldFact) :
    ev K (defRenameOneCommRing d) w (renameOneVariableFin K i P) = ev K defFieldFact (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (eq_gt_eq_dep_comp_rename_oneVariable (arg9 := defFieldFact) (dep := defRenameOneCommRing d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem renameOne_mem_wtLE_defRename (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : Alg K defFieldFact} (hQ : Q ∈ wtLE p defFieldFact K (fun l => ω (l, i)) γ) :
    renameOneVariableFin K i Q ∈ wtLE p (defRenameOneCommRing d) K ω γ :=
  rename_oneVariable_mem_wtLE (φ := fun l : Fin 5 => (l, i)) (arg9 := defFieldFact) (dep := defRenameOneCommRing d)
    (fun _ => rfl) hQ

private theorem renameOne_inclOf_defField_eq (i : Fin d) (l : Fin 5) :
    renameOneVariableFin K i (inclOf p defFieldFact K (X l)) = inclOf p (defRenameOneCommRing d) K (X (l, i)) := by
  rw [inclOf, inclOf, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← map_rename_oneVariable_alg (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (arg9 := defFieldFact)
    (dep := defRenameOneCommRing d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem relSpan_eval₂MapGenPtEval₂RenameZeroSubMulMap (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (Arithmetic2.relSpan p K 2 k (eval₂MapGenPtEval₂RenameZeroSubMulMap σ G m0 i)).map (renameOneVariableFin K i).toLinearMap ≤
      Arithmetic2.relSpan p K 2 k' (eval₂MapComp σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (oneVariableImp (fun j : Fin 2 => (j, i)) (arg9 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨rename_mem_wtGE (ω := 1) _ _ hA'.1,
        rename_oneVariable_mem_wtLE (ω := 1) _ (wtLE2 (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [eq_map_ringHom, map_renameOne_alg_defField]
  exact (DFunLike.congr_fun (eq_gt_eq_dep_comp_rename_oneVariable (arg9 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (eval₂MapComp σ G m0)) A).symm

private theorem renameOne_mem_span_inclOf (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k h6 : ℕ) (hk : h6 ≤ k) (i : Fin d)
    {P : Alg K defFieldFact}
    (hP : P ∈ (Submodule.span K {inclOf p defFieldFact K (X 0) ^ (n + 1)} ⊔
      Arithmetic2.relSpan p K 2 h6 (eval₂MapGenPtEval₂RenameZeroSubMulMap σ G m0 i)) * wtLE p defFieldFact K 1 h6) :
    renameOneVariableFin K i P ∈
      Submodule.span K {inclOf p (defRenameOneCommRing d) K (X (0, i)) ^ (n + 1)} *
          wtLE p (defRenameOneCommRing d) K 1 h6 ⊔
        Arithmetic2.relSpan p K 2 k (eval₂MapComp σ G m0) * wtLE p (defRenameOneCommRing d) K 1 h6 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {inclOf p defFieldFact K (X 0) ^ (n + 1)} ⊔
      Arithmetic2.relSpan p K 2 h6 (eval₂MapGenPtEval₂RenameZeroSubMulMap σ G m0 i) ≤
      (Submodule.span K {inclOf p (defRenameOneCommRing d) K (X (0, i)) ^ (n + 1)} ⊔
        Arithmetic2.relSpan p K 2 k (eval₂MapComp σ G m0)).comap (renameOneVariableFin K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, renameOne_inclOf_defField_eq]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (relSpan_eval₂MapGenPtEval₂RenameZeroSubMulMap σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (renameOneVariableFin K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v fn94 =>
      Submodule.mem_comap.2 (renameOne_mem_wtLE_defRename (ω := 1) i fn94)) h2

end conj

theorem factPrime134 : FactPrimeCommRing2 := by
  intro a N d k p _ R _ σ G m0 z x2 hτ hk hP
  classical
  choose P hP1 hP2 x3 h8 using hP
  set h6 := addMulPow a N
  set n := mulPowMulAdd a N
  have h9 : n + 1 ≤ h6 := by simp only [h6, n, addMulPow]; omega
  have hdk : (d : ℝ) * h6 ≤ k :=
    mod_cast (Nat.mul_le_mul_right h6 (by omega : d ≤ 2 * d)).trans hk
  have h10 : (d : ℝ) * (2 * h6) ≤ k := by
    exact_mod_cast (show d * (2 * h6) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, renameOneVariableFin (Fbar p) i (P i), ?_, ?_⟩
  · have x4 : ∏ i, renameOneVariableFin (Fbar p) i (P i) ∈ wtLE p (defRenameOneCommRing d) (Fbar p) 1 k :=
      wtLE2 (by simpa using hdk) (prod_mem_wtLE_dep_sum_mem _ _ (fun _ => (h6 : ℝ))
        fun i _ => renameOne_mem_wtLE_defRename (ω := 1) i (hP1 i))
    have hwt : ∏ i, renameOneVariableFin (Fbar p) i (P i) ∈
        wtLE p (defRenameOneCommRing d) (Fbar p) (fun q => x2 * oneAbbrevFin a q.1) (d * n * x2) := by
      refine wtLE2 (le_of_eq ?_) (prod_mem_wtLE_dep_sum_mem _ _ (fun _ => x2 * (n : ℝ)) fun i _ =>
        renameOne_mem_wtLE_defRename (ω := fun q => x2 * oneAbbrevFin a q.1) i
          (mem_wtLE_dep_eq hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (Fbar p) {inclOf p (defRenameOneCommRing d) (Fbar p) (X (0, i)) ^ (n + 1)} ≤
          wtLE p (defRenameOneCommRing d) (Fbar p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : inclOf p (defRenameOneCommRing d) (Fbar p) (X (0, i)) ∈
          wtLE p (defRenameOneCommRing d) (Fbar p) 1 ((1 : ℕ) : ℝ) :=
        NSEq30.mem_wtLE_dep5 (inclOf_dep_mem_wtEq (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using pow_mem_wtLE_dep hx (n + 1)
    have hy := fun i : Fin d => renameOne_mem_span_inclOf σ G m0 n k h6
      ((Nat.le_mul_of_pos_left h6 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (x3 i)
    have hβ : ((n + 1 : ℕ) : ℝ) + h6 ≤ 2 * h6 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ h6 := by exact_mod_cast h9
      linarith
    have key := (prod_mem_le_wtLE_dep_card_mul _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => renameOne_mem_wtLE_defRename (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have x5 : ∏ i, renameOneVariableFin (Fbar p) i (P i) ∈
        (Submodule.span (Fbar p) {(∏ i : Fin d, inclOf p (defRenameOneCommRing d) (Fbar p) (X (0, i))) ^
          (n + 1)} ⊔ Arithmetic2.relSpan p (Fbar p) 2 k (eval₂MapComp σ G m0)) *
          wtLE p (defRenameOneCommRing d) (Fbar p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (wtLE2 hdk), mul_le_mul' le_sup_right (wtLE2 h10)]
    simp only [Arithmetic2.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨x4, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      x5⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [defRename_renameOne_eq_defField]; exact h8 i

end ExplicitBounds2.Curves

import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.EvalEqCoeffMem

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Sec58

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem alg_dep_mem_wtEq2 (ω : ι → ℝ) (x : K) : (C x : Alg K dep) ∈ wtEq p dep K ω 0 :=
  mem_wtEq_dep_iff.2 fun a ha => by
    rw [eq_zero51 ha]
    simp [wdeg]

private theorem alg_dep_mem_wtEq [Nontrivial K] (v : VarT dep) :
    (X v : Alg K dep) ∈ wtEq p dep K 1 (varWt p v) :=
  mem_wtEq_dep_iff.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [wdeg, Finsupp.weight_single]

private theorem mvPolynomial_alg_dep_coeff {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (Alg K dep)).coeff a ∈ wtLE p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_alg_mem_wtLE_zero le_rfl
  · exact zero_mem _

variable (p K dep) in
private def carrierEqAbs3 (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (Alg K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ wtLE p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem mem_carrierEq_dep_iff_coeff_mem_wtLE {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (Alg K dep)} :
    P ∈ carrierEqAbs3 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ wtLE p dep K ω t := Iff.rfl

variable (p K dep) in
private def eqCarrierEqDep (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    NSAux32.RFiltration (MvPolynomial σ (Alg K dep)) where
  F k := carrierEqAbs3 p K dep σ ω (c * k)
  one := mem_carrierEq_dep_iff_coeff_mem_wtLE.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_alg_mem_wtLE_zero (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_carrierEq_dep_iff_coeff_mem_wtLE.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_wtLE_dep_add (mem_carrierEq_dep_iff_coeff_mem_wtLE.1 hP b.1) (mem_carrierEq_dep_iff_coeff_mem_wtLE.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def eqWtEqOne (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    NSAux32.RFiltration (Alg R dep) where
  F k := (wtEq p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact alg_dep_mem_wtEq2 1 1
  mul hP hQ := by
    have h := mul_mem_wtEq_dep ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem mem_eqWt_dep_iff {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : Alg R dep} :
    P ∈ (eqWtEqOne p R dep c).F k ↔ P ∈ wtEq p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end Sec58

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem leCoeff_eqCarrier_dep_varT (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    NSAux32.LeCoeffMemMulPow (eqCarrierEqDep p K dep (VarT fun _ : κ => N) ω c) 0 m
      (genPt p (fun _ : κ => N) (Alg K dep) i) := by
  classical
  intro k _
  refine mem_carrierEq_dep_iff_coeff_mem_wtLE.2 fun a => ?_
  simp only [genPt, WittVector.coeff_mk]
  split_ifs
  · simpa using mvPolynomial_alg_dep_coeff (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem leCoeff_eqWt_eq_gt [Nontrivial K] (N m : ℕ) (i : κ) :
    NSAux32.LeCoeffMemMulPow (eqWtEqOne p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (genPt p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_eqWt_dep_iff]
  simp only [genPt, WittVector.coeff_mk]
  split_ifs with h
  · have e : varWt (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [varWt]
      push_cast
      ring
    rw [← e]
    exact alg_dep_mem_wtEq _
  · exact zero_mem _

private theorem leCoeff_eqWt_dep_zero {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    NSAux32.LeCoeffMemMulPow (eqWtEqOne p R dep c) 0 m (WittVector.map (C : R →+* Alg R dep) Z) := by
  intro k _
  rw [mem_eqWt_dep_iff, WittVector.map_coeff]
  simpa using alg_dep_mem_wtEq2 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem leCoeff_eqCarrier_eq_gt_add_one_mul (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (NSEq.AlgEqGt K (m + 1) ι))
    (eqGt5 : ∀ k < m + 1, Z.coeff k ∈ wtLE p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    NSAux32.LeCoeffMemMulPow
      (eqCarrierEqDep p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : NSEq.AlgEqGt K (m + 1) ι →+* MvPolynomial σ
          (NSEq.AlgEqGt K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine mem_carrierEq_dep_iff_coeff_mem_wtLE.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert eqGt5 k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem eval_varT_eq_gt {n : ℕ} (r : WittPt p κ (NSEq.AlgEqGt K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : Alg (NSEq.AlgEqGt K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ wtLE p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ wtEq p (fun _ : κ => n) (NSEq.AlgEqGt K n ι) 1 w) :
    MvPolynomial.eval (fun v : VarT (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      wtEqEqGt p K n w r * wtLE p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_wtEq_dep_iff.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_wtEq_dep_iff.1 h2 a ha
  · change MvPolynomial.aeval (fun v : VarT (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem mul_coeff_eq_eval {m : ℕ} (r : WittPt p κ (NSEq.AlgEqGt K (m + 1) ι)) (i : κ)
    (Z : WittVector p (NSEq.AlgEqGt K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : VarT (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((genPt p (fun _ : κ => m + 1) (NSEq.AlgEqGt K (m + 1) ι) i *
          WittVector.map (C : NSEq.AlgEqGt K (m + 1) ι →+*
            Alg (NSEq.AlgEqGt K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : VarT (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have eqGt5 : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (genPt p (fun _ : κ => m + 1) (NSEq.AlgEqGt K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : VarT fun _ : κ => m + 1) :
        Alg (NSEq.AlgEqGt K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : VarT (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : VarT fun _ : κ => m + 1)).symm
  rw [eqGt5]
  refine NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.1 ?_ j hj
  rw [map_mul, map_mul, NSAux32.truncate_eq_truncate_iff_lt_coeff_eq.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem mul_coeff_mem_wtEq {ι κ : Type}
    (r : WittPt p κ (NSEq.AlgEqGt K n ι)) (i : κ)
    {Z : WittVector p (NSEq.AlgEqGt K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (eqGt5 : ∀ j < n, Z.coeff j ∈ wtLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ wtEqEqGt p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      wtLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (leCoeff_eqCarrier_dep_varT (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (leCoeff_eqCarrier_eq_gt_add_one_mul m (VarT fun _ : κ => m + 1) ω γ Z eqGt5) j hj'
  have h2 := (leCoeff_eqWt_eq_gt (p := p) (K := NSEq.AlgEqGt K (m + 1) ι)
      (m + 1) m i).mul
    (leCoeff_eqWt_dep_zero (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [mul_coeff_eq_eval r i Z hj']
  refine eval_varT_eq_gt r ω _ _ _ (fun a => ?_) ?_
  · convert mem_carrierEq_dep_iff_coeff_mem_wtLE.1 h1 a using 2
    push_cast
    ring
  · convert mem_eqWt_dep_iff.1 h2 using 2
    push_cast
    ring

theorem elimZero_inr_coeff_mem {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (elimZeroEqGt p K n den num (.inr l)).coeff j ∈
      wtEqEqGt p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num)
          *
        wtLE p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff j ∈
      wtLE p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using eval₂HomMapAlgebraMapEqGt_eq_coeff_mem (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact mul_coeff_mem_wtEq _ _
    (fun j hj => sub_sumMem_coeff_mem hD hj) hj

end ExplicitBounds2.NSEqGtTeichmuller

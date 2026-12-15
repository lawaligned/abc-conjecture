import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section

namespace ExplicitBounds2.NS393.Zero4

open MvPolynomial CoreLib.JetTheory.Jet

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def MemSupportLeWeightLemma (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma memSupport_zero_mvPolynomial (n : ℕ) : MemSupportLeWeightLemma wt n (0 : MvPolynomial σ S) := by
  simp [MemSupportLeWeightLemma]

private lemma memSupport_add2 {n : ℕ} {P Q : MvPolynomial σ S} (hP : MemSupportLeWeightLemma wt n P)
    (hQ : MemSupportLeWeightLemma wt n Q) : MemSupportLeWeightLemma wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma memSupport5 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : MemSupportLeWeightLemma wt n' P) : MemSupportLeWeightLemma wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma memSupport_add_mul {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : MemSupportLeWeightLemma wt n P)
    (hQ : MemSupportLeWeightLemma wt n' Q) : MemSupportLeWeightLemma wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma memSupport_sum_mem2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, MemSupportLeWeightLemma wt n (f i)) : MemSupportLeWeightLemma wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memSupport_zero_mvPolynomial wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memSupport_add2 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma memSupport4 {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : MemSupportLeWeightLemma wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma weightedHomogeneousComponent_eq_zero2 {n : ℕ} {P : MvPolynomial σ S} (h : MemSupportLeWeightLemma wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra h6
      have := h d (mem_support_iff.2 h6)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def IsWeightedHomogeneousAndMemSupport (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ MemSupportLeWeightLemma wt (n + 1) (P - Q)

private lemma IsWeightedHomogeneousAndMemSupport.fn216 {n : ℕ} {P Q : MvPolynomial σ S} (h : IsWeightedHomogeneousAndMemSupport wt n P Q) :
    MemSupportLeWeightLemma wt n P := by
  have := memSupport_add2 wt (memSupport4 wt h.1) (memSupport5 wt n.le_succ h.2)
  simpa using this

private lemma IsWeightedHomogeneousAndMemSupport.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : IsWeightedHomogeneousAndMemSupport wt n P Q)
    (h' : IsWeightedHomogeneousAndMemSupport wt n' P' Q') : IsWeightedHomogeneousAndMemSupport wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine memSupport_add2 wt ?_ ?_
  · exact memSupport5 wt (by omega) (memSupport_add_mul wt h.2 (h'.fn216 wt))
  · exact memSupport5 wt (by omega) (memSupport_add_mul wt (memSupport4 wt h.1) h'.2)

private lemma IsWeightedHomogeneousAndMemSupport.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : IsWeightedHomogeneousAndMemSupport wt n P Q) (k : ℕ) :
    IsWeightedHomogeneousAndMemSupport wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact memSupport_zero_mvPolynomial wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (arg75 : τ → ℕ)

private lemma isWeighted_weight_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, IsWeightedHomogeneousAndMemSupport arg75 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    IsWeightedHomogeneousAndMemSupport arg75 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C arg75 c, by rw [sub_self]; exact memSupport_zero_mvPolynomial arg75 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow arg75 k).mul arg75 ih

private lemma memSupport_monomial_and (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, IsWeightedHomogeneousAndMemSupport arg75 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    MemSupportLeWeightLemma arg75 n (f (monomial a c)) ∧ weightedHomogeneousComponent arg75 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := isWeighted_weight_monomial wt arg75 f g hX a c
  refine ⟨memSupport5 arg75 ha (hc.fn216 arg75), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weightedHomogeneousComponent_eq_zero2 arg75 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weightedHomogeneousComponent_eq_zero2 arg75 (memSupport5 arg75 h (hc.fn216 arg75))

private lemma memSupport_and_weightedHomogeneousComponent_eq (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, IsWeightedHomogeneousAndMemSupport arg75 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : MemSupportLeWeightLemma wt n P) :
    MemSupportLeWeightLemma arg75 n (f P) ∧
      weightedHomogeneousComponent arg75 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨memSupport_sum_mem2 arg75 _ _ fun a ha => (memSupport_monomial_and wt arg75 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (memSupport_monomial_and wt arg75 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma add_coeff_eq_add {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma map_add_genPt_eq {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : WittPt p ι S) (x' : WittPt p ι (Alg S fun _ : κ => m + 1))
    (φ : Alg S (fun _ : ι => m + 1) →+* Alg S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (h6 : ∀ v : VarT (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + genPt p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine add_coeff_eq_add (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, genPt, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact h6 ⟨(l, i), hi⟩

theorem factPrime41 : FactPrimeField26 := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ x2
  let φ : Alg S (fun _ : ι => m + 1) →ₐ[S] Alg S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have h6 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, eq_map_ringHom]
    unfold ev
    congr 2
    funext v
    exact (map_add_genPt_eq x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : VarT (fun _ : ι => m + 1),
      IsWeightedHomogeneousAndMemSupport (fun v : VarT (fun _ : κ => m + 1) => pow4 p m v.1.2) (pow4 p m v.1.2)
        (φ (X v)) (mulSum p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [mulSum, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : VarT (fun _ : κ => m + 1) => pow4 p m v.1.2)
          _).C_mul _
    · change Pred43 p m (pow4 p m v.1.2 + 1) (φ (X v) - mulSum p m J (X v))
      simpa [φ, aeval_X] using x2 v
  rw [h6]
  exact memSupport_and_weightedHomogeneousComponent_eq (fun v : VarT (fun _ : ι => m + 1) => pow4 p m v.1.2) _ φ (mulSum p m J)
    hX hQ

end ExplicitBounds2.NS393.Zero4

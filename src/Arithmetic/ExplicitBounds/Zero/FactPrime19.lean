import Arithmetic.ExplicitBounds.Zero.ElimEqGt
import Arithmetic.ExplicitBounds.FinrankLeFinrankIInf
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.AbsWeightOneEq
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.PowWeightEqProd

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)

section Degrees
variable {σ τ K : Type} [Field K]

private lemma mul_coeff_totalDegree_le {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma pow_coeff_totalDegree_le {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_coeff_totalDegree_le ih hP c

private lemma prod_mem_coeff_totalDegree {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_coeff_totalDegree_le (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma pderiv_totalDegree_le_totalDegree {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma map_totalDegree_le_totalDegree2 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma totalDegree_le3 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have h6 : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma pred_mul_pow2 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : Pred19 w N P) (k : ℕ) : Pred19 w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using Pred19.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

section Spaces
variable (K : Type) [Field K]

private def spanRangeFin (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))

private lemma finrank_spanRange_le_add (n d : ℕ) : Module.finrank K (spanRangeFin K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)

private lemma finite_spanRange (n d : ℕ) : Module.Finite K (spanRangeFin K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

private lemma mem_spanRange2 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ spanRangeFin K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have h6 : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h6]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp

private lemma le278 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private def linearCombinationEqGtMonomialOne {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))

variable {K}

private lemma linearCombination_coeff_eq_sum {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (linearCombinationEqGtMonomialOne K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [linearCombinationEqGtMonomialOne, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private lemma linearCombination_coeff_mem_restrictSupport {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (linearCombinationEqGtMonomialOne K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [linearCombination_coeff_eq_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _

private lemma mem65 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (linearCombinationEqGtMonomialOne K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [linearCombination_coeff_eq_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl

private lemma linearCombination_ne_zero2 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : linearCombinationEqGtMonomialOne K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [linearCombination_coeff_eq_sum, zero_mvPolynomial_coeff_eq, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp

end Spaces

private lemma weight_addOne_le_mul {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (NSEq.addOneMul p) b ≤ m * ∑ i, Finsupp.weight (NSEq.oneEqPowOne p i)
        b := by
  simp only [FactPrimeFieldCharPZero.weight_eq_sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * NSEq.oneEqPowOne p i v) = m * (b v * p ^ ((v.2 : ℕ) +
      1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [NSEq.oneEqPowOne]
  rw [hsum, NSEq.addOneMul]
  have fn94 : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ fn94

private lemma weight_addOne_eq_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (NSEq.addOneMul p) b = ∑ v ∈ b.support, b v * NSEq.addOneMul p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def prodPowMulPowSub (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀
        ℕ) :
    NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (NSEq.addOneMul p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma sumMem_eq_sum_mem_coeff_smul_prodPow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n ×
        Fin m →₀ ℕ))
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    sumMemSupport9 p K D w Δ η q = ∑ b ∈ T, q.coeff b • prodPowMulPowSub p K D w Δ η b := by
  unfold sumMemSupport9
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [prodPowMulPowSub, smul_eq_C_mul, map_mul, mul_assoc]

private lemma mul_add_mul_add_mul_add_mul {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have h6 : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have h8 : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h9 : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ h6
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h8
  have h10 : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have h11 : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have h14 : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ h9
  have h15 : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith

private lemma leImp42 : LeImpAdd := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have mulPow2 : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) mulPow2
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have h6 : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) h6

private lemma sumMem_coeff_totalDegree_le (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin n)
        K) n m)
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤
        d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * NSEq.addOneMul p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (NSEq.addOneMul p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((sumMemSupport9 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [sumMem_eq_sum_mem_coeff_smul_prodPow p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [prodPowMulPowSub, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (prod_mem_coeff_totalDegree _ _ (fun v => b v * (B * NSEq.addOneMul p v))
      (fun v _ c' => pow_coeff_totalDegree_le (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * NSEq.addOneMul p v) = B * Finsupp.weight
          (NSEq.addOneMul p) b := by
          rw [weight_addOne_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma pred_addOne_sumMem (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin n)
        K) n m)
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) (hη : ∀ v, Pred19 (NSEq.addOneMul
        p) (NSEq.addOneMul p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (NSEq.addOneMul p) b ≤ N) :
    Pred19 (NSEq.addOneMul p) N (sumMemSupport9 p K D w Δ η q) := by
  unfold sumMemSupport9
  refine Pred19.aux16 fun b hb => ?_
  refine ((Pred19.C 0 _).mul (Pred19.aux5 fun v _ => pred_mul_pow2 (hη v) (b v))).mono ?_
  rw [zero_add, ← weight_addOne_eq_sum]
  exact hwt b hb

private lemma sumMem_add_mul_add (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (hCS : CommRingAlgebraFinImpFin p K)
    (f3 : FactPrimeZero) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, Pred19 (NSEq.addOneMul p) (NSEq.addOneMul p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * NSEq.addOneMul p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (h6 : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ restrictSupportAbsLe p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ (l + 10 * n + 10) * p ^
          2 ^ l) ∧
      Pred19 (NSEq.addOneMul p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, Pred19 (NSEq.oneEqPowOne p i₀) ((l + 10 * n + 10 + ∑ i, (e'
          i).natAbs) * p ^ 2 ^ l)
        (NSEq.aevalEqGtEqGtEq p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (NSEq.oneEqPowOne p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          →
        (sumMemSupport9 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := f3 p n l y _ hn hp h6
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have h8 : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have h9 : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) h8) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (FactPrimeFieldCharPZero.imp_abs_weight_le_finite (p := p) n (2 ^
      l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ :=
      fun b => Set.Finite.mem_toFinset _
  have h10 : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (NSEq.addOneMul p) b ≤ w₀) → {b | Q b}.ncard = (G.filter
          Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter
      fun b => Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧ ∀ i,
          Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let f4 : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun h11 => G.filter fun b =>
    Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧ (c + ∑ i, (h11.1 i).natAbs) * P < Finsupp.weight
        (NSEq.oneEqPowOne p h11.2) b
  let x2 := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma f4
  let x3 := G.filter fun b => Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (NSEq.oneEqPowOne p i) b + (y + 4) * P < l * P
  have h14 : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (NSEq.oneEqPowOne p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (NSEq.oneEqPowOne p i₀) b ≤ w₀ :=
        (FactPrimeFieldCharPZero.weight_le_weight (FactPrimeFieldCharPZero.oneEq_le_addOne p i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have h15 : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (NSEq.oneEqPowOne p i₀) b}.ncard) =
            x2.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => h10 _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (h14 e i₀ b hb.1 hb.2)
  have h16 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ c * P}.ncard = Typ.card := h10 _
          fun b h => h.1
  have h17 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (NSEq.oneEqPowOne p i) b + (y + 4) * P < l * P}.ncard = x3.card :=
    h10 _ fun b h => h.1
  rw [h15, h16, h17] at hw
  let x4 := linearCombinationEqGtMonomialOne K Typ P
  have hQs : ∀ u b, b ∈ (x4 u).support → b ∈ Typ :=
    fun u b hb => mem65 Typ P u hb
  have h18 : ∀ u b, (x4 u).coeff b ∈ restrictSupportAbsLe p K n (2 ^ l) :=
    fun u b => linearCombination_coeff_mem_restrictSupport Typ P u b
  have h19 : ∀ u b, ((x4 u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (h18 u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have h20 : ∀ b ∈ Typ, Finsupp.weight (NSEq.addOneMul p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (NSEq.addOneMul p) b ≤ 2 ^ l * ∑ i, Finsupp.weight
          (NSEq.oneEqPowOne p i) b := weight_addOne_le_mul b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have h22 : ∀ u, ∀ b ∈ (x4 u).support, Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := prodPowMulPowSub p K D (W * P) Δ η
  let MulEqMul : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] NSEq.mvPolynomialFinDef
      (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have h24 : ∀ q, MulEqMul q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [MulEqMul]
  let ι := {x // x ∈ x2} ⊕ {x // x ∈ x3}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (NSEq.aevalEqGtEqGtEq p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1
          x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        x4)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ MulEqMul ∘ₗ x4)
  let f5 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => spanRangeFin K n P) (fun _ => spanRangeFin K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (NSEq.aevalEqGtEqGtEq p _ (2 ^ l) x.1.1.1 x.1.1.2 (x4
      u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (sumMemSupport9 p K D (W * P) Δ η (x4 u)).coeff x.1 := by
    intro x u
    change (MulEqMul (x4 u)).coeff x.1 = _
    rw [h24, sumMem_eq_sum_mem_coeff_smul_prodPow p K D (W * P) Δ η Typ (x4 u) (hQs u)]
  have h25 : ∀ k u, f k u ∈ f5 k := by
    rintro (x | x) u
    · rw [hf1]
      refine mem_spanRange2 K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (x4 u)).2.1
        (restrictSupportAbsLe p K n (2 ^ l)) (h18 u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine mem_spanRange2 K (le278 K ?_)
      have h := sumMem_coeff_totalDegree_le p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (x4 u) (h19 u) hΔ (fun v c' => (hη v).2 c') (fun b hb => h20 b (hQs u b hb)) x.1
      have h2 := mul_add_mul_add_mul_add_mul (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have h26 : ∀ k, Module.Finite K (f5 k) := by
    rintro (x | x) <;> exact finite_spanRange K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have h27 : T - 1 + 1 = T := Nat.sub_add_cancel h9
  have x5 : ∑ k, Module.finrank K (f5 k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ x2.card * (P + 1) ^ n + x3.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrank_spanRange_le_add K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrank_spanRange_le_add K n (T - 1)).trans ?_
            simp
      _ = (x2.card + (7 * (g + 1) * (A + 1) * W) ^ n * x3.card) * (P + 1) ^ n := by
          rw [h27, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := eq_zero36 (K := K) (ι := ι)
      (fun _ => 0) f f5 h26 (fun k u _ => h25 k u)
    x5
  refine ⟨x4 u, linearCombination_ne_zero2 Typ P hu0, h18 u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => h20 b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b x6 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (x4 u)).1 w₀
        (h22 u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ x2 :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨h14 e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (NSEq.addOneMul p) b ≤ w₀
    · have hmem : b ∈ x3 := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, x6⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (pred_addOne_sumMem p K D (W * P) w₀ Δ η (x4 u) (fun v => (hη v).1) (h22 u) b
        (mem_support_iff.2 h0))

theorem factPrime46 : FactPrimeFieldCharPFintype := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS f3 η hη hν hg hρ hp hy
  have hf : ∀ i, (elimEqGt3 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold elimEqGt3
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (eqGtPderivDetMap (p := p) (elimEqGt3 e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold eqGtPderivDetMap
    refine (map_totalDegree_le_totalDegree2 _ _).trans (totalDegree_le3 _ _ fun i j => ?_)
    exact (pderiv_totalDegree_le_totalDegree _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact sumMem_add_mul_add p K hCS f3 (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (leImp42 g δ l y _ hg hy)

end ExplicitBounds2.NS393.Zero4

import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime2

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.PredImpLeImpImpFintypeMv
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2.V.EffectiveForm
open CoreLib.ModP (Fbar)

section Sec49
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_field_eq_field_comp (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (field3 c x) = field3 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [field3]
  · intro i; cases i <;> simp [field3]

theorem field_eq_field_eq (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (field3 c x f) = field3 (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_field_eq_field_comp]; rfl

theorem field_eq_field_comp (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (field8 c x Θ a) = field8 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [field8, Polynomial.hom_eval₂, comp_field_eq_field_comp]

theorem memAeval_comp {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : MemAevalEq I c) : MemAevalEq I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isUnit_comp {Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v) :
    NSAlgAlgEq.IsUnitFieldAnd 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← field_eq_field_eq]; exact h1.map φ, by rw [← field_eq_field_comp, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← field_eq_field_eq, ← field_eq_field_comp, ← map_mul, h3 f]

theorem eval₂_castRingHom_mem_totalDegree {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (h9 : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have h10 : (1 : R) ∈ V 0 := by simpa using hint 1
  have h6 : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using h10
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have h11 : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using h10
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (h6 _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine h9 _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (h11 d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end Sec49

section EqSumEq2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem ltCoeff2 {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : NSCommRingFin.LtCoeffMem p K n y c w) (hc : c ≤ c') : NSCommRingFin.LtCoeffMem p K n y c' w :=
        by
  intro j hj
  refine NSCommRingFin.monotone_wtLE p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem ltCoeff_field (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, NSCommRingFin.LtCoeffMem p K n y 1 (c i))
    (hx : ∀ i, NSCommRingFin.LtCoeffMem p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : NSCommRingFin.LtCoeffMem p K n y d (field3 c x f) := by
  obtain ⟨-, -, -, -, hint, h8, x2, -⟩ := NSCommRingFin.factPrime114 p K n η S y
  have h := eval₂_castRingHom_mem_totalDegree (fun e : ℕ => {w | NSCommRingFin.LtCoeffMem p K n y e w})
    (fun a b hab w hw => ltCoeff2 hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (h8 e a b ha hb).1) (fun e e' a b ha hb => x2 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact ltCoeff2 h hf

theorem ltCoeff_sum_mem (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, NSCommRingFin.LtCoeffMem p K n y c (f i)) : NSCommRingFin.LtCoeffMem p K n y c (∑ i ∈
        t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, h8, -⟩ := NSCommRingFin.factPrime114 p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using ltCoeff2 (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h8 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem ltCoeff_add_mul_field (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, NSCommRingFin.LtCoeffMem p K n y 1 (c i))
    (hx : ∀ i, NSCommRingFin.LtCoeffMem p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g
        : ℕ}
    (ha : NatDegreeLeAndBounded2Coeff g a) {Θ : WittVector p S} {e : ℕ} (hΘ : NSCommRingFin.LtCoeffMem p K n y e Θ) :
    NSCommRingFin.LtCoeffMem p K n y ((g + g * e : ℕ) : ℝ) (field8 c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, x2, -⟩ := NSCommRingFin.factPrime114 p K n η S y
  have h6 : ∀ k : ℕ, NSCommRingFin.LtCoeffMem p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := x2 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : field8 c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      field3 c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine ltCoeff_sum_mem y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := x2 _ _ _ _ (ltCoeff_field y c x hc hx _ (ha.2 k).1) (h6 k)
  refine ltCoeff2 h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem ltCoeff_teichmuller_coeff_zero2 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : NSCommRingFin.LtCoeffMem p K n y c w) : NSCommRingFin.LtCoeffMem p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem ltCoeff_map_algebraMap (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    NSCommRingFin.LtCoeffMem p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine NSCommRingFin.monotone_wtLE p K n y ?_ (NSCommRingFin.algebraMap_mem_wtLE_zero p n y _)
  positivity

end EqSumEq2

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def absExistsFinImpAlg (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : WittPt p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → Alg K (fun _ : Fin s => n), (∀ j, A j ∈ wtLE p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : WittPt p (Fin s) S} {θ : S} {N : ℕ}

theorem alg_dep_mem_wtLE_dep [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : Alg K dep) ∈ wtLE p dep K 1 r := by
  classical
  refine mem_wtLE_dep_iff.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [wdeg] using hr
  · exact absurd rfl hd

theorem mem_absExists [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ absExistsFinImpAlg K n T θ N r) :
    z ∈ absExistsFinImpAlg K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => mem_wtLE_dep_iff.2 fun d hd => (mem_wtLE_dep_iff.1 (hA j) d hd).trans h, rfl⟩

theorem zero_mem_absExists2 (r : ℝ) : (0 : S) ∈ absExistsFinImpAlg K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem add_mem_absExists2 {r : ℝ} {z z' : S} (hz : z ∈ absExistsFinImpAlg K n T θ N r)
    (hz' : z' ∈ absExistsFinImpAlg K n T θ N r) :
    z + z' ∈ absExistsFinImpAlg K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem smul_mem_absExists2 {r : ℝ} (k : K) {z : S} (hz : z ∈ absExistsFinImpAlg K n T θ N r) :
    k • z ∈ absExistsFinImpAlg K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem sum_mem_absExists {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ absExistsFinImpAlg K n T θ N r) :
    ∑ i ∈ t, f i ∈ absExistsFinImpAlg K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_absExists2 r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_absExists2 (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul_mem_absExists_add [Fact p.Prime] {r d : ℝ} {Q : Alg K (fun _ : Fin s => n)}
    (hQ : Q ∈ wtLE p _ K 1 d) {z : S}
    (hz : z ∈ absExistsFinImpAlg K n T θ N r) :
    ev K _ T Q * z ∈ absExistsFinImpAlg K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mul_mem_wtLE_dep_add hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem pow_mem_absExists_zero [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ absExistsFinImpAlg K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using alg_dep_mem_wtLE_dep (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem pow_mem_absExists_mul [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → Alg K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ wtLE p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ absExistsFinImpAlg K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact mem_absExists (by positivity) (pow_mem_absExists_zero he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ absExistsFinImpAlg K n T θ N ((N + m : ℕ) * w) →
        -z ∈ absExistsFinImpAlg K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using smul_mem_absExists2 (-1 : K) hz
    refine hneg _ (sum_mem_absExists _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := mul_mem_absExists_add (hω k) (ih (k + m) (by omega))
    refine mem_absExists ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem mem_absExists_add_one [Fact p.Prime] {g : ℕ} (ω : Fin N → Alg K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ wtLE p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ NSCommRingFin.wtLEEqGt p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ absExistsFinImpAlg K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sum_mem_absExists _ _ fun a ha => ?_
  have h9 : wdeg p 1 a ≤ r := (mem_wtLE_dep_iff.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine smul_mem_absExists2 _ ?_
  rcases NSCommRingFin.option_eq_gt_elim_teichmuller_monomial_one p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact zero_mem_absExists2 _
  have hb : 0 ≤ wdeg p 1 b := zero_le36 (fun _ => zero_le_one) b
  have h10 : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have h11 : monomial b (1 : K) ∈ wtLE p (fun _ : Fin s => n) K 1 (wdeg p 1 b) :=
      mem_wtLE_dep_iff.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := mul_mem_absExists_add h11 (pow_mem_absExists_mul (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine mem_absExists ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end ExplicitBounds2.NS393.Zero4.PredImpLeImpImpFintypeMv

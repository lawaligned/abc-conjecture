import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSAddCardAdd.MvPolynomial2
import Arithmetic.ExplicitBounds.NSDominates.FieldEqElim

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

section SystemLeadImp4
variable {γ ι φ : Type}

private def sumMemSupportCoeffNatAbs2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sumMem_eq_sum_mem_coeff_natAbs {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sumMemSupportCoeffNatAbs2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem sumMem_add_le_sumMem_add_sumMem3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (P + Q) ≤ sumMemSupportCoeffNatAbs2 P + sumMemSupportCoeffNatAbs2 Q := by
  classical
  rw [sumMem_eq_sum_mem_coeff_natAbs (support_add (p := P) (q := Q)),
    sumMem_eq_sum_mem_coeff_natAbs (Finset.subset_union_left (s₂ := Q.support)),
    sumMem_eq_sum_mem_coeff_natAbs (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem sumMem_monomial_natAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    sumMemSupportCoeffNatAbs2 (monomial m c) = c.natAbs := by
  classical
  unfold sumMemSupportCoeffNatAbs2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sumMem_sum_mem_le_sum_mem_sumMem {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sumMemSupportCoeffNatAbs2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [sumMemSupportCoeffNatAbs2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (sumMem_add_le_sumMem_add_sumMem3 _ _).trans (Nat.add_le_add_left ih _)

private def elimEqGtInlSome : γ ⊕ ι → Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def sumEqGt (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def eqGt6 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem sumEq_add_eqGt_eq (s : γ ⊕ ι →₀ ℕ) :
    sumEqGt s + eqGt6 s = s.sum fun _ e => e := by
  unfold sumEqGt eqGt6
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def mapDomainElimEqAdd (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ →₀ ℕ :=
  s.mapDomain elimEqGtInlSome + Finsupp.single (.inl none) (K - sumEqGt s) +
    Finsupp.single (.inr (.inl none)) (K - eqGt6 s)

private def fn14 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (mapDomainElimEqAdd K s) (P.coeff s)

private theorem field_monomial_eq_mul {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    field3 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [field3, eval₂_monomial]

private theorem prod_eq_gt_elim {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumEqGt s * M ^ eqGt6 s := by
  unfold sumEqGt eqGt6 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem field_eq_none_mul_inl_none_pow (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    field3 c' x (fn14 φ K P) = (c' none * x (.inl none)) ^ K * field3 c t P := by
  have fn94 : ∀ v, Sum.elim c' x (elimEqGtInlSome (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [elimEqGtInlSome, hc, hx]
  have h8 : ∀ s ∈ P.support, field3 c' x (monomial (mapDomainElimEqAdd K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * field3 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sumEq_add_eqGt_eq s
    have e1 : c' none ^ sumEqGt s * c' none ^ (K - sumEqGt s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ eqGt6 s * x (.inl none) ^ (K - eqGt6 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [field_monomial_eq_mul, field_monomial_eq_mul, mapDomainElimEqAdd,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [fn94, mul_pow, Finsupp.prod_mul, prod_eq_gt_elim, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [fn14, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h8

private theorem bounded2_mul (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 K P) :
    Bounded2 (2 * K) (fn14 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sumEq_add_eqGt_eq s
    rw [mapDomainElimEqAdd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : sumMemSupportCoeffNatAbs2 (fn14 φ K P) ≤ sumMemSupportCoeffNatAbs2 P :=
      (sumMem_sum_mem_le_sum_mem_sumMem _ _).trans_eq (by simp only [sumMem_monomial_natAbs]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end SystemLeadImp4

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded2_6 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (NSAddCardAdd.mvPolynomial12 σ σ g g' P 0).1 h hP

private theorem bounded2_one_mvPolynomial3 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (NSAddCardAdd.mvPolynomial12 σ σ 0 0 0 0).2.2.1 i

private theorem bounded2_sub2 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (NSAddCardAdd.mvPolynomial12 σ σ g 0 P 0).2.2.2.2.1 hP

private theorem bounded2_add_one_add3 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (NSAddCardAdd.mvPolynomial12 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem bounded2_add_mul2 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (NSAddCardAdd.mvPolynomial12 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded2_mul_pow2 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (NSAddCardAdd.mvPolynomial12 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem add_add4 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((NSAddCardAdd.mvPolynomial12 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded2_card_mul_prod (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((NSAddCardAdd.mvPolynomial12 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem bounded2_add_one_pow {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : NatDegreeLeAndBounded2Coeff g q) (hr : Bounded2 g r) : Bounded2 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have arg18 : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded2 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => bounded2_6 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (bounded2_add_mul2 (hq.2 i) (bounded2_mul_pow2 hr i))
  refine bounded2_6 ?_ (add_add4 _ _ arg18)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def inlNoneMulInrInl (K A : ℕ) (p3 : MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (f3 f4 : φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ) : MvPolynomial (Option γ ⊕
             NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * p3 * (∏ f, f3 f) *
      (∏ f, (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) * X (.inr
          (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) ^ A
          * f4 f)

private def inlNoneMul2 (K e : ℕ) (p3 p4 : MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (f3 : φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ) : MvPolynomial (Option γ ⊕
             NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * p4 * p3 * (∏ f, f3 f) *
    (∏ f, (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) * X (.inr
        (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def elimInlNone (K A : ℕ) (p3 : MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (f3 f4 : φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (f5 : φ × ζ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ) :
    NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * p3 * (∏ f, f3 f) *
        (∏ f, (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) * X (.inr
            (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true))
              ^ A * f4 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false))
              ^ A * f4 f))
    fun h8 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, f3 f) *
        (∏ f, (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) * X (.inr
            (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) ^
            A * f4 f) *
      (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 h8.1 h8.2.1)) * f5 (h8.1, h8.2.2))

open Classical in
private theorem commRing_inlNone_elimInl (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (p3 p4 : MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (f3 f4 : φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (f5 : φ × ζ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        field3 c' x p3 = (c' none * x (.inl none)) ^ K * field3 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        field3 c' x p4 =
          (c' none * x (.inl none)) ^ K * field3 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, field3 c' x (f3 f) =
          (c' none * x (.inl none)) ^ K * field3 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (eqGt5 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ φ1 : φ × ζ, field3 c' x (f5 φ1) =
          (c' none * x (.inl none)) ^ K * field3 c t ((𝒜.z φ1.1 φ1.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, field3 c' x (f4 f) = (c' none * x (.inl none)) ^ K *
          field3 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    NSDominates.FieldCharImpAlgOfSize.CommRingOptionImp 𝒜 A e (inlNoneMulInrInl K A p3 f3 f4) (inlNoneMul2 K e p3 p4 f3) (elimInlNone K A p3 f3 f4
        f5) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [inlNoneMulInrInl, map_mul, map_pow, NSDominates.FieldCharImpAlgOfSize.field_eq_elim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have h8 := NSDominates.FieldCharImpAlgOfSize.field_eq_field_eval 𝒜 hW c t Θ hΘ
    have h9 : ∀ j s, field3 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f s)) ^
              A * f4 f) =
        (c' none * x (.inl none)) ^ K *
          NSDominates.FieldCharImpAlgOfSize.sumInrInl A x (field3 c t 𝒜.D)
            (fun f => field3 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, NSDominates.FieldCharImpAlgOfSize.field_eq_elim, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        NSDominates.FieldCharImpAlgOfSize.sumInrInl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [inlNoneMulInrInl, inlNoneMul2, h8, map_mul, map_pow, map_prod, NSDominates.FieldCharImpAlgOfSize.field_eq_elim,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h9]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [elimInlNone, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, NSDominates.FieldCharImpAlgOfSize.field_eq_elim, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            eqGt5 R c' x c t hc hx, h9] at h'
          exact (NSDominates.FieldCharImpAlgOfSize.mul_eq_iff_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [elimInlNone, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, NSDominates.FieldCharImpAlgOfSize.field_eq_elim, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h9] at h'
          exact (NSDominates.FieldCharImpAlgOfSize.mul_eq_iff_mul_eq_mul_add hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [elimInlNone, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, NSDominates.FieldCharImpAlgOfSize.field_eq_elim, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h9]
          exact (NSDominates.FieldCharImpAlgOfSize.mul_eq_iff_mul_eq_mul_add hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [elimInlNone, Option.elim]
          simp only [map_mul, map_pow, map_prod, NSDominates.FieldCharImpAlgOfSize.field_eq_elim, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            eqGt5 R c' x c t hc hx, h9]
          exact (NSDominates.FieldCharImpAlgOfSize.mul_eq_iff_mul hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem bounded2_mul_add_mul {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {p3 p4 : MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ}
    {f3 f4 : φ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ}
    {f5 : φ × ζ → MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ} (hD : Bounded2 H p3) (hP :
             Bounded2 H p4)
    (hB : ∀ f, Bounded2 H (f3 f)) (hE : ∀ f, Bounded2 H (f4 f)) (eqGt5 : ∀ φ1, Bounded2 H (f5 φ1)) :
    Bounded2 (4 * (g + 2) * (H + 2)) (inlNoneMulInrInl K A p3 f3 f4) ∧
      Bounded2 (4 * (g + 2) * (H + 2)) (inlNoneMul2 K e p3 p4 f3) ∧
      ∀ l, Bounded2 (4 * (g + 2) * (H + 2)) (elimInlNone K A p3 f3 f4 f5 l) := by
  have h8 : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have h9 : ∀ u v : Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ, Bounded2 (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => bounded2_add_mul2 (bounded2_one_mvPolynomial3 u) (bounded2_one_mvPolynomial3 v)
  have b1 : Bounded2 (card φ * H) (∏ f, f3 f) := by
    simpa using bounded2_card_mul_prod Finset.univ f3 fun f _ => hB f
  have b2 : Bounded2 (card φ * (1 + 1))
      (∏ f, (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) * X (.inr
          (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)) :
        MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ)) := by
    simpa using bounded2_card_mul_prod Finset.univ _ fun f _ => h9 _ _
  have h10 : ∀ (j : Fin 4) (s : Bool), Bounded2 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f s)) ^ A *
          f4 f :
        MvPolynomial (Option γ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption ι φ) ℤ) := by
    intro j s
    simpa using add_add4 Finset.univ _ fun f _ =>
      bounded2_add_mul2 (bounded2_add_mul2 (bounded2_one_mvPolynomial3 _) (bounded2_mul_pow2 (bounded2_one_mvPolynomial3 _) A)) (hE f)
  have b3 : Bounded2 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * p3 * (∏ f, f3 f) *
        (∏ f, (X (.inr (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) * X (.inr
            (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_mul_pow2 (bounded2_one_mvPolynomial3 _) A) hD) b1) b2)
      (bounded2_one_mvPolynomial3 _)) (bounded2_one_mvPolynomial3 _)
  refine ⟨bounded2_6 ?_ (bounded2_add_mul2 (bounded2_mul_pow2 (h9 _ _) (K + 1)) (bounded2_add_mul2 b3 (h10 2 true))),
    bounded2_6 ?_ (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2
      (h9 _ _) hP) hD) b1) b2) (bounded2_one_mvPolynomial3 _)) (bounded2_mul_pow2 (h9 _ _) K))
      (bounded2_mul_pow2 (bounded2_one_mvPolynomial3 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := bounded2_add_one_add3 (bounded2_6 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (bounded2_add_mul2 (bounded2_one_mvPolynomial3 (.inr (.inr (.inr 1)))) (h10 2 true)))
      (bounded2_6 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (bounded2_sub2 (bounded2_add_mul2 (bounded2_one_mvPolynomial3 (.inr (.inr (.inr 0)))) (h10 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have x2 := bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2
      (bounded2_mul_pow2 (bounded2_one_mvPolynomial3 (.inr (.inl none))) A) hD) b1) b2) (bounded2_one_mvPolynomial3 (.inr (.inr (.inr 1))))
    refine bounded2_6 ?_ (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_mul_pow2 (h9 _ _) (K + 1)) x2) hsub)
    nlinarith
  · have x2 := bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_add_mul2
      (bounded2_mul_pow2 (bounded2_one_mvPolynomial3 (.inr (.inl none))) A) b1) b2)
      (bounded2_one_mvPolynomial3 (.inr (.inr (.inr 0))))) (bounded2_one_mvPolynomial3 (.inr (.inr (.inr 1))))
    refine bounded2_6 ?_ (bounded2_add_mul2 (bounded2_add_mul2 (bounded2_mul_pow2 (h9 _ _) (K + 1))
      (bounded2_add_mul2 x2 (h10 2 true))) (bounded2_add_mul2 (bounded2_one_mvPolynomial3 _) (eqGt5 _)))
    nlinarith

private theorem addPow_le {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (b : ℕ) :
    addPowAdd a b ≤ G' b := by
  obtain ⟨⟨hmono, x2⟩, hG'⟩ := h
  have h8 : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (x2 y)
  have fn99 : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (h8 _)
  calc addPowAdd a b ≤ G b := x2 b
    _ ≤ G (G^[8] b) := hmono (fn99 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem mul_add_mul_add_one_pow_add (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ addPowAdd a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem aux304 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (b1 : Bounded2 K 𝒜.D) (hPK : Bounded2 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded2 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (h8 : ∀ φ1 : φ × ζ, Bounded2 K ((𝒜.z φ1.1 φ1.2).eval (-𝒜.W.coeff 0)))
    (h6 : ∀ f, Bounded2 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded2 (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded2 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded2 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ NSDominates.FieldCharImpAlgOfSize.CommRingOptionImp 𝒜 A e den cof
          num := by
  have hb := bounded2_mul_add_mul (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (bounded2_mul (φ := φ) K b1) (bounded2_mul (φ := φ) K hPK)
    (fun f => bounded2_mul (φ := φ) K (hBK f)) (fun f => bounded2_mul (φ := φ) K (h6 f))
    (fun φ1 => bounded2_mul (φ := φ) K (h8 φ1))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, commRing_inlNone_elimInl 𝒜 hW K A e (fn14 φ K 𝒜.D)
    (fn14 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => fn14 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => fn14 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun φ1 => fn14 φ K ((𝒜.z φ1.1 φ1.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => field_eq_none_mul_inl_none_pow K _ b1.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => field_eq_none_mul_inl_none_pow K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => field_eq_none_mul_inl_none_pow K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx φ1 => field_eq_none_mul_inl_none_pow K _ (h8 φ1).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => field_eq_none_mul_inl_none_pow K _ (h6 f).1 c' x c t hc hx

theorem HeightResidueShort.predImp_fintypeMv3 : PredImpStructure NSAddCardAdd.FintypeMvPolynomialNatDegree := by
  intro a G G' x2 γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨x3, h8, x4, x5⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded2 g (-𝒜.W.coeff 0) := bounded2_sub2 (h8.2 0)
  have hβ : ∀ f, Bounded2 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => bounded2_add_one_pow (x5 f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have h9 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded2 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine bounded2_6 ?_ (bounded2_card_mul_prod Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have h6 : ∀ f, Bounded2 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine bounded2_6 ?_ (bounded2_add_mul2 x3 (bounded2_card_mul_prod _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    aux304 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (bounded2_6 (hgb.trans h9) x3) hPK (fun f => bounded2_6 h9 (hβ f))
    (fun φ1 => bounded2_6 h9 (bounded2_add_one_pow (x4 φ1.1 φ1.2) hr)) h6
  have hT := (mul_add_mul_add_one_pow_add a g).trans (addPow_le x2 g)
  exact ⟨den, cof, num, bounded2_6 hT h1, bounded2_6 hT h2,
    fun l => bounded2_6 hT (h3 l), hp⟩

end ExplicitBounds2.NS393.Zero4

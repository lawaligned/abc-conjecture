import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldNumberFieldFintype
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4
open Fintype (card)

namespace NSAevalElimEq

theorem field_eq_aeval_elim2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    field3 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem field_optionEquivLeft_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    field8 c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [field8, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [field3]
  | add p q hp hq => simp [field8, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [field8, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, field_eq_aeval_elim2]

theorem aeval_eq_gt_mul_eq_pow_mul {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def sumMemRange2 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem aeval_eq_gt_elim {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (sumMemRange2 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [sumMemRange2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aeval_eq_gt_mul_eq_pow_mul (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem bounded2_homogeneousComponent {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q)
    (k : ℕ) :
    Bounded2 g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem bounded2_mul_add_one_sumMem {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q) :
    Bounded2 (3 * g + 1) (sumMemRange2 Q g) := by
  have h := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega)
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial none) (g - k))
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (bounded2_homogeneousComponent hQ k) some))
  rw [Finset.card_range] at h
  exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega) h

theorem field_eq_zero {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : field3 (algebraMap F K ∘ c) t f = 0) : field3 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      field3 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (field3 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [field3, ψ]
      · cases i <;> simp [field3, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have h9 : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have h10 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) h9
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) h10
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aeval_eq_gt_elim_optionEquivLeft_symm_eq {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        field8 c x Θ p := by
  rw [← field_optionEquivLeft_eq_aeval, AlgEquiv.apply_symm_apply]

theorem aeval_eq_gt_elim_rename_some_eq {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        field3 c x p := by
  rw [aeval_rename, field_eq_aeval_elim2]
  rfl

theorem bounded2_mul_add_one_optionEquivLeft_symm {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : NatDegreeLeAndBounded2Coeff N p) :
    Bounded2 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_add_one (by rwa [AlgEquiv.apply_symm_apply])

theorem natDegree_mul_derivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : NatDegreeLeAndBounded2Coeff g W) :
    NatDegreeLeAndBounded2Coeff (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (hW.2 (k + 1))
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem field_derivative_ne_zero {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h6 : W.Monic) (hW : field8 c x ϑ W = 0)
    (h8 : ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree c x ϑ W) : field8 c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h6.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [field8] at hW
  have := h8 _ (Polynomial.degree_derivative_lt h6.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h6.coeff_natDegree] at this
  simp [field3] at this
  exact_mod_cast this

theorem le46 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ addPowAdd a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem mul27 {G : ℕ → ℕ} (inverse : FieldImpPolynomial G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h6 : W.Monic)
    (hW : NatDegreeLeAndBounded2Coeff N W)
    (h9 : field8 c t ϑ W = 0) (h8 : ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded2 N b₁) (h₂ : Bounded2 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 (G N) D ∧
      Bounded2 (2 * G N + 1 + N) P ∧ field3 c t D ≠ 0 ∧
      field3 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', x2, h10⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h6 hW
    (NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3 h₂) h9 h8
        (by rwa [field_optionEquivLeft_eq_aeval])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (bounded2_mul_add_one_optionEquivLeft_symm hb') h₁, x2, ?_⟩
  rw [map_mul, aeval_eq_gt_elim_optionEquivLeft_symm_eq, h10, field_optionEquivLeft_eq_aeval, mul_assoc, hy]

def elimOptionEquivLeftSymm {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem bounded2_mul_add_one_pow_aeval_elimOption {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : NatDegreeLeAndBounded2Coeff g B) (hA : ∀ l, NatDegreeLeAndBounded2Coeff g (A l))
    (hBA : ∀ l, field8 c t ϑ B * x l = field8 c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : Bounded2 g Q) :
    Bounded2 (10 * (g + 1) ^ 2) (aeval (elimOptionEquivLeftSymm B A) (sumMemRange2 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (elimOptionEquivLeftSymm B A) (sumMemRange2 Q g)) =
        field8 c t ϑ B ^ g * field3 c x Q := by
  constructor
  · refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul_aeval (bounded2_mul_add_one_sumMem hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega) (bounded2_mul_add_one_optionEquivLeft_symm hB)
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (bounded2_mul_add_one_optionEquivLeft_symm hB)
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _))
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by omega) (bounded2_mul_add_one_optionEquivLeft_symm (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (elimOptionEquivLeftSymm B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (field8 c t ϑ B) fun i =>
            field8 c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aeval_eq_gt_elim_optionEquivLeft_symm_eq c t ϑ B
      · simp only [elimOptionEquivLeftSymm, Option.elim_some, Sum.elim_inl, map_mul, aeval_eq_gt_elim_optionEquivLeft_symm_eq,
            aeval_X]
      · simp only [elimOptionEquivLeftSymm, Option.elim_some, Sum.elim_inr, aeval_eq_gt_elim_optionEquivLeft_symm_eq, hBA]
    rw [this, aeval_eq_gt_elim hQ.1, field_eq_aeval_elim2]

theorem aeval_elimEq_rename_inl {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        field3 c x p := by
  rw [aeval_rename, field_eq_aeval_elim2]
  rfl

theorem aeval_elimEq_eval₂_rename {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = field8 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, field8]
  congr 1
  · ext q
    · simp [field3]
    · exact aeval_elimEq_rename_inl c x Θ v (X _)
  · simp [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt]

theorem aeval_elimEq_rename_elim {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = field3 c (v ∘ co) p := by
  rw [aeval_rename, field_eq_aeval_elim2]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem mul_add_le_mul_add_one_pow (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem mul_add_mul_add_one_le_mul (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end NSAevalElimEq
end ExplicitBounds2.NS393.NSFieldAlgebraMv

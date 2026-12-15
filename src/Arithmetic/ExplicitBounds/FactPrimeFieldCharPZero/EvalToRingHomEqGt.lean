import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.SmulAddMulPowCoeff
import Arithmetic.ExplicitBounds.NSEq.FieldNumberFieldFin

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSEq

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def absZeroEq6 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : SpaceImpSubmodule K R s H} {B : Type} [DecidableEq B] (𝒯 : ImpFinImp p K Φ g B)
    (η : B → Fin m → mvPolynomialFinDef R s m) (N : ℕ) (Q₀ : mvPolynomialFinDef R s m) :
    ℕ → B → mvPolynomialFinDef R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      smul_add_one_eq_evens_one_smul (𝒯.pos β) (η β) (𝒯.exchange β h).subMulEval₂AlgebraMapComp N
        (absZeroEq6 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : SpaceImpSubmodule K R s H} {B : Type} [DecidableEq B] (𝒯 : ImpFinImp p K Φ g B)
  (η : B → Fin m → mvPolynomialFinDef R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem eq_root {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem absZero_root_eq (Q₀ : mvPolynomialFinDef R s m) (n : ℕ) :
    absZeroEq6 p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [absZeroEq6]

omit [CharP K p] in
private theorem absZero_add_one_eq_smulAdd_pos_exchange (Q₀ : mvPolynomialFinDef R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    absZeroEq6 p K 𝒯 η N Q₀ (n + 1) β =
      smul_add_one_eq_evens_one_smul (𝒯.pos β) (η β) (𝒯.exchange β h).subMulEval₂AlgebraMapComp N
        (absZeroEq6 p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [absZeroEq6, h]

omit [CharP K p] in
theorem mvPolynomial_absZero_eq (n : ℕ) (β : B) :
    ∃ L : mvPolynomialFinDef R s m →ₗ[R] mvPolynomialFinDef R s m, ∀ Q₀,
      absZeroEq6 p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, absZero_root_eq]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).subMulEval₂AlgebraMapComp ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [absZero_add_one_eq_smulAdd_pos_exchange 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem absZero_eq_absZero (Q₀ : mvPolynomialFinDef R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    absZeroEq6 p K 𝒯 η N Q₀ n β = absZeroEq6 p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [eq_root 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [absZeroEq6]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [absZeroEq6]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [absZero_add_one_eq_smulAdd_pos_exchange 𝒯 η N Q₀ n h, absZero_add_one_eq_smulAdd_pos_exchange 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem absZero_depth_eq_smulAdd (Q₀ : mvPolynomialFinDef R s m) {β : B} (h : β ≠ 𝒯.root) :
    absZeroEq6 p K 𝒯 η N Q₀ (𝒯.depth β) β =
      smul_add_one_eq_evens_one_smul (𝒯.pos β) (η β) (𝒯.exchange β h).subMulEval₂AlgebraMapComp N
      (absZeroEq6 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, absZero_add_one_eq_smulAdd_pos_exchange 𝒯 η N Q₀ r h,
    absZero_eq_absZero 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem eval₂_toRingHom_eq_gt
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (eval₂DefEqGt p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : mvPolynomialFinDef R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.Struct2 p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (absZeroEq6 p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [absZero_root_eq, 𝒯.jacRootEqOne]
  have h6 : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with fn94
    · rw [fn94]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.leEval₂DefEqGt β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 fn94 _ v.2.isLt).symm
  have f3 : z.f (𝒯.exchange β hr).subMulEval₂AlgebraMapCompOptionFin ^ N * z.f (𝒯.exchange β hr).subMulEval₂AlgebraMapComp ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, subMul_mul_subMul_eq, map_one, one_pow]
  have h8 := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (absZeroEq6 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at h8
  rw [absZero_depth_eq_smulAdd 𝒯 η N Q₀ hr, smul_add_one_eq_evens_one_smul, eval₂_mul, eval₂_C, aeval_eq_bind₁, h8, h6,
    𝒯.jacJacMul β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (absZeroEq6 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * f3

end ExplicitBounds2.FactPrimeFieldCharPZero

import Arithmetic.ExplicitBounds.RothTheorem.FactPrimeFintypeDecidableEqImp

noncomputable section

namespace ExplicitBounds2.RothTheorem2.NSIsWeightedHomogeneous
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem aeval_isWeightedHomogeneous {σ τ R : Type*} [CommRing R] {w : σ → ℕ} {w' : τ → ℕ}
    {φ : MvPolynomial τ ℤ} {D : ℕ} (hφ : IsWeightedHomogeneous w' φ D) {g : τ → MvPolynomial σ R}
    (hg : ∀ t, IsWeightedHomogeneous w (g t) (w' t)) : IsWeightedHomogeneous w (aeval g φ) D := by
  rw [φ.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R),
    ← hφ (mem_support_iff.mp ha)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod _ _ _ fun t _ => (hg t).pow (a t)

section Structure
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem isWeightedHomogeneous_pow_mul_pow_sub_mul_pow {σ : Type*} (W : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ)
    (hi : i ≤ m)
    (hf : IsWeightedHomogeneous W f (e * p ^ i)) :
    IsWeightedHomogeneous W (C (p : ℤ) ^ i * f ^ p ^ (m - i)) (e * p ^ m) := by
  rw [← C_pow]
  have h := (hf.pow (p ^ (m - i))).C_mul ((p : ℤ) ^ i)
  convert h using 1
  rw [smul_eq_mul, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem isWeightedHomogeneous_eq_gt_one_mul_pow {idx : Type}
    (w : idx → ℕ) {Φ : MvPolynomial idx ℤ} {D : ℕ}
    (hΦ : IsWeightedHomogeneous w Φ D) (m : ℕ) :
    IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2) (wittStructureInt p Φ m)
        (D * p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have h6 := wittStructureInt_prop p Φ m
  conv at h6 => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one]
      at h6
  have hR : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ) (D * p ^ m) := by
    refine aeval_isWeightedHomogeneous (w' := fun b => w b * p ^ m) ?_ fun b => ?_
    · intro a ha
      have h := hΦ ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] at h ⊢
      rw [← h, Finset.sum_mul]
      simp only [mul_assoc]
    · rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      simp only [map_mul, map_pow, rename_C, rename_X]
      exact isWeightedHomogeneous_pow_mul_pow_sub_mul_pow p _ _ (w b) i m
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (isWeightedHomogeneous_X ℤ (fun x : idx × ℕ => w x.1 * p ^ x.2) (b, i))
  have hS : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i)) (D * p ^ m) :=
    IsWeightedHomogeneous.sum _ _ _ fun i hi =>
      isWeightedHomogeneous_pow_mul_pow_sub_mul_pow p _ _ D i m (Finset.mem_range.mp hi).le
          (ih i (Finset.mem_range.mp hi))
  have hT : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (C (p : ℤ) ^ m * wittStructureInt p Φ m) (D * p ^ m) := by
    have heq : C (p : ℤ) ^ m * wittStructureInt p Φ m =
        bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ -
          ∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i) := by
      rw [← h6]; ring
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hR hS
  intro a ha
  apply hT
  rw [← C_pow, coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

end Structure

section Sec69
variable {p : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R] (W : σ → ℕ)

def IsWeightedHomogeneousCoeffMul (e : ℕ) (x : WittVector p (MvPolynomial σ R)) : Prop :=
  ∀ j, IsWeightedHomogeneous W (x.coeff j) (e * p ^ j)

variable {W}

omit [Fact p.Prime] in
theorem IsWeightedHomogeneousCoeffMul.aux409 {e f : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : IsWeightedHomogeneousCoeffMul W e x)
    (h : e = f) :
    IsWeightedHomogeneousCoeffMul W f x := h ▸ hx

theorem isWeighted_zero_wittVector_mvPolynomial2 (e : ℕ) : IsWeightedHomogeneousCoeffMul W e (0 : WittVector p (MvPolynomial σ R)) :=
    fun j => by
  rw [WittVector.zero_coeff]; exact isWeightedHomogeneous_zero R W _

theorem IsWeightedHomogeneousCoeffMul.add {e : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : IsWeightedHomogeneousCoeffMul W e x)
    (hy : IsWeightedHomogeneousCoeffMul W e y) : IsWeightedHomogeneousCoeffMul W e (x + y) := fun j => by
  rw [WittVector.add_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous (fun _ : Fin 2 => e) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) e :=
    (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
  refine aeval_isWeightedHomogeneous (isWeightedHomogeneous_eq_gt_one_mul_pow p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem IsWeightedHomogeneousCoeffMul.mul {e f : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : IsWeightedHomogeneousCoeffMul W e x)
    (hy : IsWeightedHomogeneousCoeffMul W f y) : IsWeightedHomogeneousCoeffMul W (e + f) (x * y) := fun j => by
  rw [WittVector.mul_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous ![e, f] (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (e + f) := by
    simpa using (isWeightedHomogeneous_X ℤ ![e, f] 0).mul (isWeightedHomogeneous_X ℤ ![e, f] 1)
  refine aeval_isWeightedHomogeneous (isWeightedHomogeneous_eq_gt_one_mul_pow p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem isWeighted_zero_wittVector_mvPolynomial (c : ℤ) : IsWeightedHomogeneousCoeffMul W 0 (c : WittVector p (MvPolynomial σ R)) :=
    fun j => by
  rw [← map_intCast (WittVector.map (Int.castRingHom (MvPolynomial σ R)) :
      WittVector p ℤ →+* WittVector p (MvPolynomial σ R)) c, WittVector.map_coeff, eq_intCast,
    ← map_intCast (C : R →+* MvPolynomial σ R), zero_mul]
  exact isWeightedHomogeneous_C W _

theorem IsWeightedHomogeneousCoeffMul.pow {e : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : IsWeightedHomogeneousCoeffMul W e x)
    (k : ℕ) :
    IsWeightedHomogeneousCoeffMul W (k * e) (x ^ k) := by
  induction k with
  | zero => simpa using isWeighted_zero_wittVector_mvPolynomial (p := p) (W := W) 1
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hx

theorem isWeighted_sum_mem_prod {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R))
    (e : ι → ℕ)
    (hx : ∀ i ∈ s, IsWeightedHomogeneousCoeffMul W (e i) (x i)) : IsWeightedHomogeneousCoeffMul W (∑ i ∈ s, e i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeighted_zero_wittVector_mvPolynomial (p := p) (W := W) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).mul
        (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem isWeighted_sum_mem {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R)) (e : ℕ)
    (hx : ∀ i ∈ s, IsWeightedHomogeneousCoeffMul W e (x i)) : IsWeightedHomogeneousCoeffMul W e (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeighted_zero_wittVector_mvPolynomial2 (p := p) (R := R) (W := W) e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).add
        (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

end Sec69

section Universal
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K] (w : ι → ℕ)

omit [Fact p.Prime] in
theorem isWeighted_varT_dep_eq (l : ι) :
    IsWeightedHomogeneousCoeffMul (fun v : VarT dep => w v.1.1 * p ^ v.1.2) (w l) (genPt p dep K l) := fun j => by
  rw [genPt, WittVector.coeff_mk]
  split_ifs with h
  · exact isWeightedHomogeneous_X K (fun v : VarT dep => w v.1.1 * p ^ v.1.2) (⟨(l, j), h⟩ : VarT dep)
  · exact isWeightedHomogeneous_zero K _ _

theorem isWeighted_varT_dep_eq_gt_one_mul {d : ℕ} (G : MvPolynomial ι ℤ) (hG : G.IsWeightedHomogeneous w d) :
    IsWeightedHomogeneousCoeffMul (fun v : VarT dep => w v.1.1 * p ^ v.1.2) d (aeval (genPt p dep K) G) := by
  rw [G.as_sum, map_sum]
  refine isWeighted_sum_mem _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, Finsupp.prod]
  refine ((isWeighted_zero_wittVector_mvPolynomial _).mul (isWeighted_sum_mem_prod a.support _ (fun l => a l * w l)
    fun l _ => (isWeighted_varT_dep_eq K w l).pow (a l))).aux409 ?_
  rw [zero_add, ← hG (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum]
  rfl

omit [Fact p.Prime] in
theorem wdeg_eq_mul (n : ℕ) (a : Mon (fun _ : ι => n)) :
    wdeg p (fun l => (w l : ℝ)) a =
      (p : ℝ) / (p : ℝ) ^ n *
          (Finsupp.weight (fun v : VarT (fun _ : ι => n) => w v.1.1 * p ^ v.1.2) a : ℝ) := by
  simp only
      [wdeg, varWt, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
      nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ]
  ring

end Universal

end ExplicitBounds2.RothTheorem2.NSIsWeightedHomogeneous

namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NSIsWeightedHomogeneous

theorem factPrime68 : FactPrimeFintypeDecidableEqImp := by
  intro p _ ι _ _ w n d j G hG _
  rw [wtEq, mem_restrictSupport_iff]
  intro a ha
  have h := isWeighted_varT_dep_eq_gt_one_mul (p := p) (dep := fun _ : ι => n) (ModP.Fbar p) w G hG j
    (mem_support_iff.mp (Finset.mem_coe.mp ha))
  show wdeg p (fun l => (w l : ℝ)) a = _
  rw [wdeg_eq_mul, h]
  push_cast
  ring

end ExplicitBounds2.RothTheorem2

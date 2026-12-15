import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroEqGt

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem eq_gt_teichmuller_mul_monomial_one_eq {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : WittPt p ι S) (I : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ pow4 p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [pow4, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem eval₂HomMapAlgebraMap_eq_gt_map {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    NSEq.eval₂HomMapAlgebraMap p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (NSEq.eval₂HomMapAlgebraMap p K z P) := by
  have h : NSEq.eval₂HomMapAlgebraMap p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (NSEq.eval₂HomMapAlgebraMap p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [NSEq.eval₂HomMapAlgebraMap, WittVector.map_coeff]
    · simp [NSEq.eval₂HomMapAlgebraMap]
  exact RingHom.congr_fun h P

private theorem mul_sumMem_coeff_eq {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * sumMemRangeSubOne n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (truncate_mul_sumMem_eq n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem sum_mem_eqTo_eq_gt_mul {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : NSEq.AlgEqGt K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : NSEq.AlgEqGt K n (α ⊕ β)} (hn : 0 < n) (e3 : NSEq.eval₂HomMapAlgebraMapEqGt p K n
        (β := β) den ≠ 0)
    (hA : A ∈ wtLE p _ K 1 b) (hV : NSEq.field11 p K n den num A) :
    ∑ I ∈ eqToFinsetDef p (fun _ : α ⊕ β => n) b, D p K I A *
      ((eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - pow4 p I)) *
        ev K _ (elimZeroEqGt p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : NSEq.AlgEqGt K n (α ⊕ β) →+* S := (φ : NSEq.AlgEqGt K n (α ⊕ β) →+* S)
  set x2 := eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den
  set d₀ := φ (x2.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => e3 ?_
    have h0 : x2.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change x2.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ x2) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : WittPt p (α ⊕ β) S := WittPt.map ψ (genPt p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (NSEq.eval₂HomMapAlgebraMap p K (fun a => genPt p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ x2 * y l =
      WittVector.map ψ (NSEq.eval₂HomMapAlgebraMap p K (fun a => genPt p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : WittPt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (genPt p _ K (.inl a)) := by
    funext a
    simp [η, X, WittPt.map]
  have hden : NSEq.eval₂HomMapAlgebraMap p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ x2 := by
    rw [hxl, eval₂HomMapAlgebraMap_eq_gt_map]
    rfl
  have h6 : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, eval₂HomMapAlgebraMap_eq_gt_map, ← hy l]
      simp [η]
  have h8 : ∀ I : Mon fun _ : α ⊕ β => n, φ (ev K _ (elimZeroEqGt p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ pow4 p I * ev K _ η (monomial I 1) := fun I => by
    rw [eq_map_ringHom, ← eq_gt_teichmuller_mul_monomial_one_eq]
    congr 1
    refine eq152 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [elimZeroEqGt, WittPt.map, η]
    · have key : WittPt.map ψ (elimZeroEqGt p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ x2 * sumMemRangeSubOne n (WittVector.map ψ x2)) := by
        simp only [WittPt.map, elimZeroEqGt, Sum.elim_inr, NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl, map_mul, map_neg,
            map_sub,
          map_sumMem_eq_sumMem, ← hy l, X, x2, eval₂HomMapAlgebraMapEqGt2]
        ring
      rw [key, mul_sumMem_coeff_eq i.2, ← map_pow, mul_comm, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff,
        WittVector.map_coeff, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff]
      rfl
  have hsupp : (field42 p _ K A).support ⊆ eqToFinsetDef p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => mem_eqTo_iff_wdeg_one_le.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := mem_wtLE_dep_iff.1 (mem_wtLE_dep_sub I hA) a (mem_support_iff.mpr ha)
    linarith [zero_le36 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ eqToFinsetDef p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := pow_le_pow_sub hn (mem_eqTo_iff_wdeg_one_le.1 hI)
        rw [map_mul, map_mul, map_pow, h8 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [genPt_eq] using eq_map_ringHom φ (genPt p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, mul_mul X η A hsupp]
    _ = 0 := by rw [h6, mul_zero]

theorem sum_mem_eqTo_eq (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : NSEq.AlgEqGt K n (α ⊕ β)} (hn
        : 0 < n)
    (e3 : NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0) (hA : A ∈ wtLE p _ K 1 b)
    (hV : NSEq.field11 p K n den num A) :
    ∑ I ∈ eqToFinsetDef p (fun _ : α ⊕ β => n) b, D p K I A *
      ((eval₂HomMapAlgebraMapEqGt2 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - pow4 p I)) *
        ev K _ (elimZeroEqGt p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (NSEq.AlgEqGt K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact sum_mem_eqTo_eq_gt_mul (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn e3 hA hV

end ExplicitBounds2.NSEqGtTeichmuller

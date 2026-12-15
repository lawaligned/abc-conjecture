import Support.NSAux.LeCoeffMemMulPow

noncomputable section

namespace ExplicitBounds2

open NSAux32

theorem pow_mem_mul {S : Type} [CommRing S] (Φ : RFiltration S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem prod_mem_sum_mem2 {S ι : Type} [CommRing S] (Φ : RFiltration S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def abs2 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_abs_iff_mem {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ abs2 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem mem_abs_eq_zero (a : R) : C a ∈ abs2 (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem mvPolynomial_mem_abs (v : σ) : (X v : MvPolynomial σ R) ∈ abs2 w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def eqAbsOne : RFiltration (MvPolynomial σ R) where
  F := abs2 w
  one := C_1 (R := R) ▸ mem_abs_eq_zero w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem monotone_eqAbs_eq2 : Monotone (eqAbsOne (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem mem_abs_iff_pred {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ abs2 w (N : ℤ) ↔ Pred19 w N P := by
  simp only [mem_abs_iff_mem, Pred19, Nat.cast_le]

theorem prod_eq_gt_pow_mem_abs_weight {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ abs2 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ abs2 w' (Finsupp.weight w b) := by
  have h : _ ∈ abs2 w' _ := prod_mem_sum_mem2 (eqAbsOne w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using pow_mem_mul (eqAbsOne w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem aeval_mem_abs {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ abs2 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ abs2 w x) :
    aeval φ Q ∈ abs2 w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (eqAbsOne w').mul (mem_abs_eq_zero w' (Q.coeff b))
    (prod_eq_gt_pow_mem_abs_weight w w' φ hφ b)
  rw [zero_add] at h
  exact monotone_eqAbs_eq2 w' (hQ b hb) h

end ExplicitBounds2

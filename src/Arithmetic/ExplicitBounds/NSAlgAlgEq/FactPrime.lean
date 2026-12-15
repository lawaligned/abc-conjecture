import Arithmetic.ExplicitBounds.NSAlgAlgEq.LtCoeffIffTruncateEq

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem ltCoeff_eval (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : NSEq.LtCoeffEq m a b) : NSEq.LtCoeffEq m (f.eval a) (f.eval b) := by
  rw [ltCoeff_iff_truncate_eq] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem ltCoeff_add_verschiebung_pow {j : ℕ} (θ t : WittVector p A) :
    NSEq.LtCoeffEq j (θ + verschiebung^[j] t) θ := by
  have hz : NSEq.LtCoeffEq j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [ltCoeff_iff_truncate_eq] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem eval_add_verschiebung_pow [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : NSEq.LtCoeffEq j (g.eval θ) 0) (t :
        WittVector p A) :
    (g.eval (θ + verschiebung^[j] t)).coeff j =
      (g.eval θ).coeff j + t.coeff 0 * ((Polynomial.derivative g).eval θ).coeff 0 ^ p ^ j := by
  obtain ⟨k, hk⟩ := g.binomExpansion θ (verschiebung^[j] t)
  have hs := eq_iterate_verschiebung (x := g.eval θ) fun i hi => (h0 i hi).trans (zero_coeff _ _ _)
  have he : g.eval (θ + verschiebung^[j] t) = verschiebung^[j] ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) := by
    rw [hk, iterate_map_add, iterate_map_add, ← iterate_verschiebung_mul_left,
      ← iterate_verschiebung_mul_left, ← hs]
    ring
  have hc := iterate_verschiebung_coeff (p := p) ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) j 0
  rw [zero_add] at hc
  rw [he, hc]
  simp only [add_coeff_zero, mul_coeff_zero, iterate_frobenius_coeff, shift_coeff, add_zero,
    iterate_verschiebung_coeff_eq_zero _ hj, zero_mul, mul_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

private def addVerschiebungPow (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem ltCoeff_add_one_eval [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : NSEq.LtCoeffEq j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    NSEq.LtCoeffEq (j + 1) (g.eval (addVerschiebungPow g j θ)) 0 ∧ NSEq.LtCoeffEq j (addVerschiebungPow g j θ)
        θ := by
  refine ⟨fun i hi => ?_, ltCoeff_add_verschiebung_pow _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact ltCoeff_eval g (ltCoeff_add_verschiebung_pow _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [addVerschiebungPow, eval_add_verschiebung_pow      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def absZeroEq9 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => addVerschiebungPow g (n + k) (absZeroEq9 g n θ k)

private theorem ltCoeff_add_eval_absZero [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : NSEq.LtCoeffEq n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    NSEq.LtCoeffEq (n + k) (g.eval (absZeroEq9 g n θ k)) 0 ∧ NSEq.LtCoeffEq n (absZeroEq9 g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (absZeroEq9 g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := ltCoeff_add_one_eval g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact ltCoeff_eval _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem ltCoeff_add_absZero [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : NSEq.LtCoeffEq n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (h6 : k ≤ l) :
    NSEq.LtCoeffEq (n + k) (absZeroEq9 g n θ l) (absZeroEq9 g n θ k) := by
  induction l, h6 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l h6 ih =>
    obtain ⟨h1, -, h3⟩ := ltCoeff_add_eval_absZero g hn h0 hu l
    have s := (ltCoeff_add_one_eval g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem factPrime81 : FactPrimeCommRingCharPPolynomial := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (absZeroEq9 g n θ (i + 1)).coeff i
  have h6 (m : ℕ) : NSEq.LtCoeffEq (m + 1) θ' (absZeroEq9 g n θ (m + 1)) := fun i hi =>
    (ltCoeff_add_absZero g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [ltCoeff_eval g (h6 i) i i.lt_succ_self, (ltCoeff_add_eval_absZero g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (ltCoeff_add_eval_absZero g hn h0 hu (i + 1)).2.1 i hi

end ExplicitBounds2.NSAlgAlgEq

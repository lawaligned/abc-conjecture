module
public import Support.NSAux.IndicEqZero
public import Support.NSAux.Lemmas4
public import Support.NSExistsFinsetLe.EqZeroMin

@[expose] public section

namespace NSAux31
open Finset

variable {k : ℕ}
lemma neImpImp (x y : BoolCube k) : ∑ t, subOnePow ℝ k x t * subOnePow ℝ k y t = indic (x = y) * 2 ^ k := by
  rw [← sum_pow_inv_mul two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [subOne_eq_subOne2 t]; field_simp
lemma subOne_zero_eq_one (x : BoolCube k) : subOnePow ℝ k 0 x = 1 := by simp [subOnePow]
lemma of_exists4 (f : BoolCube k → ℝ) : ∃ c : BoolCube k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * subOnePow ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * subOnePow ℝ k ξ v, by simp [subOne_zero_eq_one, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, subOne_eq_subOne2 _ u]
  rw [← sum_indic_eq_mul_eq2 u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [subOne_eq_subOne2 _ v, neImpImp]; field_simp
lemma conv (c : BoolCube k → ℝ) (g : BoolCube k) :
    ∑ u, (∑ ξ, c ξ * subOnePow ℝ k ξ u) * (∑ ξ, c ξ * subOnePow ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * subOnePow ℝ k ξ g := by
  simp only [sum_mul_sum, subOne_add_eq_subOne2]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => indic (ξ = η) * (2 ^ k * (c ξ * c η * subOnePow ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← neImpImp, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_indic_eq_indic, sq]

lemma existsLe (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BoolCube k, ∀ ξ ≠ 0,
    2 * ∑ p, subOnePow ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ BoolCube a × BoolCube a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : BoolCube a → BoolCube a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => subOnePow ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => indic (w u = 0) * 2 ^ a) fun u _ => by
      rw [← neImpImp]
      refine sum_congr rfl fun v _ => ?_
      simp only [subOne_zero_eq_one, mul_one]
      simp only [subOnePow, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [indic_eq_zero (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [indic_eq_zero h0, indic_eq_one_prj]; split_ifs <;> simp

end NSAux31

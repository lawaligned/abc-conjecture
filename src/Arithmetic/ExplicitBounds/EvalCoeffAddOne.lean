import Arithmetic.ExplicitBounds.EvalMemMulAnd
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff

noncomputable section

namespace ExplicitBounds2

open MvPolynomial NSAux32 WittVector

section vanishing

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem mem_ker_truncate_eq {m n : ℕ} (hmn : m ≤ n) {x : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x ∈ RingHom.ker (truncate (p := p) (R := S) m) := by
  rw [mem_ker_truncate] at hx ⊢
  exact fun i hi => hx i (hi.trans_le hmn)

private theorem add_coeff_eq_coeff_add_coeff {n : ℕ} (x : WittVector p S) {y : WittVector p S}
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  rw [mem_ker_truncate] at hy
  have coeff_select (P : ℕ → Prop) [DecidablePred P] (v : WittVector p S) (l : ℕ) :
      (select P v).coeff l = if P l then v.coeff l else 0 := by
    simp [select]
  have h6 : ∀ l < n, (select (fun l => ¬l < n) x).coeff l = 0 := fun l hl => by
    simp [coeff_select, hl]
  have h8 := Eq2.lt_add_coeff_eq h6 hy
  have hdisj (l : ℕ) : (select (· < n) x).coeff l = 0 ∨
      (select (fun l => ¬l < n) x + y).coeff l = 0 := by
    by_cases hl : l < n
    · exact Or.inr (h8.1 l hl)
    · exact Or.inl (by simp [coeff_select, hl])
  have hsplit : x + y = select (· < n) x + (select (fun l => ¬l < n) x + y) := by
    rw [← add_assoc, select_add_select_not]
  rw [hsplit, coeff_add_of_disjoint n _ _ hdisj, h8.2]
  simp [coeff_select]

private theorem sum_mem_coeff_eq {ι : Type} (s : Finset ι) {n : ℕ}
    (f : ι → WittVector p S) (hf : ∀ i ∈ s, f i ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      add_coeff_eq_coeff_add_coeff _ (Ideal.sum_mem _ fun k hk => hf k (by simp [hk])),
      ih fun k hk => hf k (by simp [hk])]

variable [CharP S p]

private theorem mul_coeff_eq_coeff {n : ℕ} (z : WittVector p S) {w : WittVector p S}
    (hw : w ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  rw [mem_ker_truncate] at hw
  have hmul := iterate_verschiebung_mul_coeff z (w.shift n) 0 n
  rw [Function.iterate_zero, id, pow_zero, pow_one, zero_add, ← eq_iterate_verschiebung hw,
    shift_coeff, add_zero] at hmul
  exact hmul

private theorem mul_mem_ker_truncate {m n : ℕ} {x y : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) m))
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x * y ∈ RingHom.ker (truncate (p := p) (R := S) (m + n)) := by
  rw [mem_ker_truncate] at hx hy ⊢
  rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy, iterate_verschiebung_mul]
  exact fun i hi => iterate_verschiebung_coeff_eq_zero _ hi

variable (p S) in
private def eqKerTruncate : RFiltration (WittVector p S) where
  F x := (RingHom.ker (truncate (p := p) (R := S) (-x).toNat)).toAddSubgroup
  one := (mem_ker_truncate _ _).2 fun _ hi => by simp at hi
  mul {x y _ _} ha hb := mem_ker_truncate_eq (by omega) (mul_mem_ker_truncate ha hb)

private theorem mem_eqKer_zero (x : WittVector p S) :
    x ∈ (eqKerTruncate p S).F 0 :=
  (mem_ker_truncate _ _).2 fun _ hi => by simp at hi

private theorem monotone_eqKer : Monotone (eqKerTruncate p S).F :=
  fun _ _ hxy _ hw => mem_ker_truncate_eq (p := p) (by omega) hw

end vanishing

theorem eval₂_coeff_add_one (p : ℕ) [Fact p.Prime] {Λ S σ : Type} [CommRing Λ] [CommRing S]
    [CharP S p] [Fintype σ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (P : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c a P).coeff (j + 1) =
      ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
        (eval₂ c (fun i => Eq2.translate j (a i)) P).coeff (j + 1) := by
  set I := fun n => RingHom.ker (truncate (p := p) (R := S) n)
  set t : σ → WittVector p S := fun i => Eq2.translate j (a i)
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have h6 (i : σ) : a i = t i + h i := (add_sub_cancel _ _).symm
  have hI (i : σ) : h i ∈ I (j + 1) := by
    simp only [I, hh, t, mem_ker_truncate, ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
    intro l hl
    simp [Eq2.translate, Nat.lt_succ_iff.1 hl]
  have hcoeff (i : σ) : (h i).coeff (j + 1) = (a i).coeff (j + 1) := by
    conv_rhs => rw [h6 i, add_coeff_eq_coeff_add_coeff _ (hI i)]
    simp [t, Eq2.translate]
  have h8 (Q : MvPolynomial σ Λ) : (eval₂ c t Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
    refine truncate_eq_truncate_iff_lt_coeff_eq.1 ?_ 0 j.zero_le
    rw [hom_eval₂, hom_eval₂]
    congr 1
    funext i
    exact Eq2.truncate_add_one_translate j (a i)
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hRI : R ∈ I (j + 2) := by
    have hT := (eval₂_mem_mul_and c (eqKerTruncate p S) 0 (j + 1)
      P.totalDegree t h P monotone_eqKer (fun _ => mem_eqKer_zero _)
      (fun i => ⟨mem_eqKer_zero _, hI i⟩) le_rfl).2
    rw [show t + h = a from funext fun i => (h6 i).symm] at hT
    exact mem_ker_truncate_eq (by omega) hT
  have hsum : ∀ i ∈ Finset.univ, eval₂ c t (pderiv i P) * h i ∈ I (j + 1) :=
    fun i _ => Ideal.mul_mem_left _ _ (hI i)
  rw [show eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) by rw [hR]; ring,
    add_coeff_eq_coeff_add_coeff _ (Ideal.add_mem _ (Ideal.sum_mem _ hsum)
      (mem_ker_truncate_eq (by omega) hRI)),
    add_coeff_eq_coeff_add_coeff _ (mem_ker_truncate_eq (by omega) hRI),
    (mem_ker_truncate _ _).1 hRI (j + 1) (by omega), add_zero, add_comm,
    sum_mem_coeff_eq _ _ hsum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_coeff_eq_coeff _ (hI i), h8, hcoeff]

end ExplicitBounds2

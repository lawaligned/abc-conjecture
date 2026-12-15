module

public import Arithmetic.CoreLib.ExistsImpAndExistsImpTheoremImp

@[expose] public section

open Finset Filter Topology

namespace CoreLib

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def ExistsZeroLtAndLe (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ ExistsImpEqGtDef ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem ExistsImpEqGtDef.existsImp_smul3 (h : ExistsImpEqGtDef S T) (c : ℚ) : ExistsImpEqGtDef (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [smul_eq_smul11, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem ExistsImpEqGtDef.existsImp_smul2 [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : ExistsImpEqGtDef ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine ExistsImpEqGtDef.aux36 (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem ExistsZeroLtAndLe.one_le15 (h : ExistsZeroLtAndLe H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem ExistsImpEqGtDef.existsZero3 (h : ExistsImpEqGtDef S T) (hH : 1 ≤ H) : ExistsZeroLtAndLe H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem ExistsImpEq.existsZero2 [Nonempty V] (h : ExistsImpEq S T) : ∃ H, ExistsZeroLtAndLe H S T := by
  obtain ⟨q, hq, h⟩ := h.zero_lt_and_existsImp
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem ExistsZeroLtAndLe.mono (h : ExistsZeroLtAndLe H S T) (hH : H ≤ H') : ExistsZeroLtAndLe H' S T :=
  let ⟨q, hq, h6, h⟩ := h
  ⟨q, hq, h6.trans hH, h⟩

protected theorem ExistsZeroLtAndLe.trans (h : ExistsZeroLtAndLe H S T) (h' : ExistsZeroLtAndLe H' T U) : ExistsZeroLtAndLe (H * H') S U := by
  obtain ⟨q, hq, h6, h⟩ := h
  obtain ⟨q', hq', h8, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h6 h8 (by positivity) ((Nat.cast_nonneg q).trans h6)
  · have := (h.existsImp_smul3 q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem ExistsZeroLtAndLe.aux301 (h : ExistsZeroLtAndLe H S T) (h' : ExistsImpEqGtDef T U) : ExistsZeroLtAndLe H S U := by
  simpa using h.trans (h'.existsZero3 le_rfl)

theorem ExistsImpEqGtDef.aux229 (h : ExistsImpEqGtDef S T) (h' : ExistsZeroLtAndLe H T U) : ExistsZeroLtAndLe H S U := by
  simpa using (h.existsZero3 le_rfl).trans h'

protected theorem ExistsZeroLtAndLe.tensorProd {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : ExistsZeroLtAndLe H S T) (h' : ExistsZeroLtAndLe H' S' T') : ExistsZeroLtAndLe (H * H') (tensorProd S S') (tensorProd T T') := by
  obtain ⟨q, hq, h6, h⟩ := h
  obtain ⟨q', hq', h8, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h6 h8 (by positivity) ((Nat.cast_nonneg q).trans h6)
  · convert h.tensorProd h' using 1
    funext z
    simp only [tensorProd, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem ExistsZeroLtAndLe.aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, ExistsZeroLtAndLe (H i) (S i) (T i)) :
    ExistsZeroLtAndLe (∏ i, H i) (aux3 S) (aux3 T) := by
  choose q hq h6 h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => h6 i
  · convert ExistsImpEqGtDef.aux3 h using 1
    funext z
    simp [aux3, prod_mul_distrib]

protected theorem ExistsZeroLtAndLe.powerOf (h : ExistsZeroLtAndLe H S T) (n : ℕ) : ExistsZeroLtAndLe (H ^ n) (powerOf n S) (powerOf n T) := by
  simpa [powerOf_eq_aux_eq] using ExistsZeroLtAndLe.aux3 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem ExistsZeroLtAndLe.existsZero_pow_sub_powerOf [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : ExistsZeroLtAndLe (H ^ (n - m)) (powerOf m T) (powerOf n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have h9 : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have h10 : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 h9) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) h10 k
  · have h1 : ExistsImpEqGtDef ((t : ℚ) ^ k • powerOf m T) (tensorProd (powerOf m T) (powerOf k T)) :=
      ExistsImpEqGtDef.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [tensorProd, powerOf, ht, mul_comm]
    have h2 := ((ExistsImpEqGtDef.existsImp_smul2 (t.sign ^ k) _).trans h1).trans (powerOf_add_powerOf T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem tensorProd_allEq_eq_univ [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    fn15 B (tensorProd (allEq (A := A) univ) T) x = ∑ a, fn15 (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [fn15]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [tensorProd, allEq, this]
  · intro p
    simp [tensorProd, allEq]

theorem ExistsImpEqGtDef.eq_eq_eq [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : ExistsImpEqGtDef S (tensorProd (allEq (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, ExistsImpEqGtDef (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => fn15 (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, tensorProd_allEq_eq_univ, Finset.sum_apply]

end CoreLib

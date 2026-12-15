import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

variable [Pred13]

section lists

private theorem filter_map_sum_eq {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem univ_finset_filter_map {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filter_map_sum_eq, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem absInr_le2 (hn : 0 < n) (l : NSAux11.Struct16 ι κ φ s) : NSAux11.absInrInl ι κ φ n s l
    ≤ n := by
  rcases l with m | c | x2 | x3 | u <;> simp [NSAux11.absInrInl] <;> omega

theorem inr_inl_struct_mem (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : NSAux11.Struct16 ι κ φ s) ∈ (NSAux11.filterEqGtAbsInr κ i : Finset
        (NSAux11.Struct16 ι κ φ s)) := by
  simp [NSAux11.filterEqGtAbsInr]

theorem filterEq_finset_struct_subset_filterEq {i j : Fin s} (h : j ≤ i) : (NSAux11.filterEqGtAbsInr κ j : Finset (NSAux11.Struct16 ι
    κ φ s)) ⊆ NSAux11.filterEqGtAbsInr κ i := by
  intro l hl
  rcases l with m | c | x2 | ⟨j', m⟩ | u <;> simp [NSAux11.filterEqGtAbsInr] at hl ⊢
  exact hl.trans h

theorem filterEq_finset_struct_subset (i : Fin s) : (NSAux11.filterEqGt2 κ : Finset (NSAux11.Struct16 ι κ φ s)) ⊆
    NSAux11.filterEqGtAbsInr κ i := by
  intro l hl
  rcases l with m | c | x2 | ⟨j', m⟩ | u
      <;> simp [NSAux11.filterEqGtAbsInr, NSAux11.filterEqGt2] at hl ⊢

def absInlEqGtAbs {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    NSAux11.Struct16 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def fn28 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    NSAux11.Struct16 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_eq_gt_symm {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : NSAux11.Struct16 ι κ φ s) :
    eval (fun a => w (e.symm a)) (absInlEqGtAbs e ρ u i l) = fn28 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [absInlEqGtAbs, fn28] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem absEq_eq_inr_eq (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (NSAux11.cardFin ι n s k + 1)) (l : NSAux11.Struct16 ι κ φ s) :
    NSAux11.absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = fn28 ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [h8, fn28]; split_ifs <;> rfl)

theorem modEq_absEq_eq_inr (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : NSAux11.Struct16 ι κ φ s) :
    fn28 ρ u i z l ≡ NSAux11.absEqZero (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [fn28, NSAux11.absEqZero]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem absEq_eq_inr_inl (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : NSAux11.Struct16 ι κ φ s) (hl : l ∈ (NSAux11.filterEqGtAbsInr κ j :
        Finset (NSAux11.Struct16 ι κ φ s))) :
    NSAux11.absEqZero (s := s) (k := k) n z ρ u (.inr (.inl j)) l = NSAux11.absEqZero (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [NSAux11.filterEqGtAbsInr] at hl; simp [NSAux11.absEqZero, hl, hl.trans h])

theorem absEq_eq_inl_eq (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : NSAux11.Struct16 ι κ φ s) (hl : l ∈ (NSAux11.filterEqGt2 κ : Finset
        (NSAux11.Struct16 ι κ φ s))) :
    NSAux11.absEqZero (s := s) (k := k) n z ρ u (.inl ()) l = NSAux11.absEqZero (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [NSAux11.filterEqGt2] at hl <;> rfl

theorem modEq_zMOD_pow_absInr (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ} (hy :
        NSAux11.ModEqZMODPow p n y' (NSAux11.absEqZero (s := s) (k := k) n z ρ u))
    {v w : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)} {l : NSAux11.Struct16 ι κ φ s}
    (h : NSAux11.absEqZero (s := s) (k := k) n z ρ u v l = NSAux11.absEqZero (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ NSAux11.absInrInl ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (absInr_le2 hn l))

end spec

section le_and_div_le

private theorem zero_lt_oneDiv2 {k : ℕ} (hk : 1 ≤ k) : 0 < NSAux11.oneDivMul2 k := by
  have h6 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold NSAux11.oneDivMul2
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos h6 2))

private theorem oneDiv_div_pow_le {k : ℕ} (hk : 1 ≤ k) : NSAux11.oneDivMul2 k / (k : ℝ) ^ 2 ≤ 1 := by
  have h8 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h8
  rw [div_le_one (by linarith)]
  unfold NSAux11.oneDivMul2
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem eqZero_one_le_eqZero {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : NSAux11.eqZeroOneDivMul k s 1 ≤
    NSAux11.eqZeroOneDivMul k s j := by
  have h6 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold NSAux11.eqZeroOneDivMul
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold NSAux11.powAddDefEqZeroEq; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (zero_lt_oneDiv2 hk).le (sq_nonneg _)) (oneDiv_div_pow_le hk) (by omega)

end le_and_div_le

end ExplicitBounds2.NSFactPrimeLt

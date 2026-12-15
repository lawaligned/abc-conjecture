import Arithmetic.ExplicitBounds.NSEqGtExists.SumMulEqMin
import Arithmetic.ExplicitBounds.FintypeDecidable

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p} {n : ℕ} {ζ : Struct71 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem isUniform9 {q : ℕ} [NeZero q] {E : σ → Omega → ZMod q}
    (h : IsUniform fun ω α => E α ω) (β : σ) : IsUniform (E β) :=
  h.comp (ModP.cardDiv2 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem dist_eq_gt_one (hz : AddFintypeDecidableEq ζ κ κ₁ l) (E E' : σ → Omega → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : IsUniform fun ω α => E α ω) (h6 : IsUniform fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ModP.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ h6 fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have h8 : ∀ F : σ → Omega → ZMod (p ^ n), (IsUniform fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ h6, Finset.sum_insert hβ, h8 E hE,
      h8 E' h6]
    refine (dist_dist2 _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (isUniform9 hE β) (isUniform9 h6 β)

end Points

def GlobalSystemDegreeFnFinsetPrimes19 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (P : Nat.Primes) (E E' : σ → Omega → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.fn268 → IsUniformEqGt ((P : ℕ) ^ n) Z E p → IsUniformEqGt ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.eq32 P E a) (S.eq32 P E' a) ≤ (∑ x, (a x : ℝ)) * S.mulLamMul (p + p')

theorem globalSystem18 : GlobalSystemDegreeFnFinsetPrimes19 := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE h6 hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans h6.2)
  have h8 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.field93 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.memFieldLe P hP).2 n.cast_nonneg
  have hH (α : σ) : ModP.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.field93) :=
    (fintypeDecidable19 _ Z E E' p p' hE h6 hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h8 hp))
  have h := dist_eq_gt_one (S.memAddFintypeLam P hP) E E' a hE.1 h6.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [FinsetPrimesMem.mulLamMul, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def GlobalSystemDegreeFnFinsetPrimesFintype : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → Omega → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.fn268 → IsUniform (fun ω α => E α ω) →
    dist (S.eq32 P E a) (S.eq32 P E b) = sqrtEqGt S a b ∧ nrm (S.eq32 P E a) = sqrtEqGt S a 0 ∧
      inner_ (S.eq32 P E a) (S.eq32 P E b) = sumMulEqMin S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section Sec42

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sumMul_eq_gt_sub (S : FinsetPrimesMem d n) (u v : σ × Fin n → ℝ) :
    sumMulEqMin S (fun x => u x - v x) (fun x => u x - v x) =
      sumMulEqMin S u u - sumMulEqMin S u v - sumMulEqMin S v u + sumMulEqMin S v v := by
  simp only [sumMulEqMin, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem sumMul_le_mul_sum (S : FinsetPrimesMem d n) (c : σ × Fin n → ℝ) :
    sumMulEqMin S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.zeroLe5
  simp only [sumMulEqMin, eqMin, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end Sec42

theorem globalSystem63 : GlobalSystemDegreeFnFinsetPrimesFintype := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : inner_ (S.eq32 P E u) (S.eq32 P E v) =
      sumMulEqMin S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.memAddFintypeLam P hP).gram E u v hU
  have h8 (u : σ × Fin n → ℝ≥0) : nrm (S.eq32 P E u) ^ 2 =
      sumMulEqMin S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, MetricCone.inner_, dist_self]
    ring
  have hdist : dist (S.eq32 P E a) (S.eq32 P E b) ^ 2 =
      sumMulEqMin S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [sumMul_eq_gt_sub, ← hip, ← hip, ← hip, ← hip, MetricCone.inner_, MetricCone.inner_, MetricCone.inner_, MetricCone.inner_,
      dist_self, dist_self, dist_comm (S.eq32 P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [sqrtEqGt, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [sqrtEqGt, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← h8]
    exact (Real.sqrt_sq dist_nonneg).symm

def GlobalSystemDegreeFnFinsetPrimes3 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    sqrtEqGt S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem globalSystem80 : GlobalSystemDegreeFnFinsetPrimes3 := by
  intro A d n S σ _ _ a b
  have := S.zeroLe5
  rw [sqrtEqGt, Real.sq_sqrt']
  exact max_le (sumMul_le_mul_sum S _) (by positivity)

def GlobalSystemDegreeFnFinsetPrimes23 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), MemRenamingGroupIsUniform S (fun P E => S.eq32 P E a) ∧
      MemRenamingGroupIsUniform S fun P E => S.field128 P E a

theorem globalSystem53 : GlobalSystemDegreeFnFinsetPrimes23 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.memAddFintypeLam P hP).field157 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.field157 E a g hU

end ExplicitBounds2.NSEqGtExists

module

public import Arithmetic.CoreLib.Networks.IntegralAddAbsDirProj

@[expose] public section

open Finset Real
noncomputable section
namespace CoreLib.NSAbsSumMem.NSPred
open Networks Networks.NSAbsDirProj
variable {V : Type} [Fintype V] [Nonempty V]

private theorem aux80 (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem mul_abs_sub_abs (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := aux80 g (Nat.zero_le i)
  have h2 := aux80 g hij
  have h3 := aux80 g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def Pred62 (y : V → Plane) (θ : ℝ) (p : Plane) : Prop := p ∈ Set.range y ∧ ∀ v, dirProj θ (y v) ≤ dirProj θ p

omit [Fintype V] [Nonempty V] in
theorem Pred62.le {y : V → Plane} {θ θ' : ℝ} {p q : Plane} (hp : Pred62 y θ p) (hq : Pred62 y θ' q) :
    dirProj θ q ≤ dirProj θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem Pred62.eq_dirProj {y : V → Plane} {θ : ℝ} {p : Plane} (hp : Pred62 y θ p) : fn191 (Set.range y) θ = dirProj θ p :=
  le_antisymm (range_le2 hp.2) (dirProj_le (isBounded_range2 y) hp.1 θ)

theorem zero_eq7 (y : V → Plane) : ∃ P : ℝ → Plane, (∀ θ, Pred62 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick x2 using fun g : Plane → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (dirProj θ)), fun θ => ⟨⟨_, rfl⟩, x2 _⟩, ?_⟩
  have : dirProj (2 * π) = dirProj 0 := by
    funext p
    simp [dirProj]
  simp only [this]

private theorem sin_sub_mul_dirProj (φ a b : ℝ) (e : Plane) :
    sin (b - a) * dirProj φ e = sin (b - φ) * dirProj a e - sin (a - φ) * dirProj b e := by
  simp only [dirProj, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem Pred62.aux139 {y : V → Plane} {φ a b : ℝ} {p q : Plane} (hp : Pred62 y a p) (hq : Pred62 y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : dirProj φ q ≤ dirProj φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : dirProj a (q - p) ≤ 0 := by rw [dirProj_sub_eq_dirProj]; linarith [hp.le hq]
  have h4 : 0 ≤ dirProj b (q - p) := by rw [dirProj_sub_eq_dirProj]; linarith [hq.le hp]
  have h5 : sin (b - a) * dirProj φ (q - p) ≤ 0 := by
    rw [sin_sub_mul_dirProj]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have h6 := nonpos_of_mul_nonpos_right h5 hpos
  rw [dirProj_sub_eq_dirProj] at h6
  linarith

private def mulAdd (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem aux432 {y : V → Plane} {P : ℝ → Plane} (hP : ∀ θ, Pred62 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |dirProj φ (P b) - dirProj φ (P a)| ≤
      mulAdd (fun θ => dirProj φ (P θ)) φ (fn191 (Set.range y) φ) (fn191 (Set.range y) (φ + π)) b -
      mulAdd (fun θ => dirProj φ (P θ)) φ (fn191 (Set.range y) φ) (fn191 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, dirProj φ (P θ) ≤ fn191 (Set.range y) φ := fun θ => dirProj_le (isBounded_range2 y) (hP θ).1 φ
  have hm : ∀ θ, -dirProj φ (P θ) ≤ fn191 (Set.range y) (φ + π) := fun θ =>
    dirProj_add_eq_sub φ (P θ) ▸ dirProj_le (isBounded_range2 y) (hP θ).1 (φ + π)
  have h6 : b ≤ φ → dirProj φ (P a) ≤ dirProj φ (P b) := fun h => by
    have := (hP a).aux139 (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => dirProj_add_eq_sub (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → dirProj φ (P b) ≤ dirProj φ (P a) := fun h h' => (hP a).aux139 (hP b) h.le hab h'
  have h8 : φ + π < a → dirProj φ (P a) ≤ dirProj φ (P b) := fun h => by
    have := (hP a).aux139 (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [dirProj_add_eq_sub, dirProj_add_eq_sub] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [mulAdd]
  by_cases h1 : b ≤ φ
  · have := h6 h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := h8 (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem sum_mem_range_abs {y : V → Plane} {P : ℝ → Plane} (hP : ∀ θ, Pred62 y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |dirProj φ (P (t (i + 1)) - P (t i))| ≤
      2 * (fn191 (Set.range y) φ + fn191 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (fn191 (Set.range y) φ + fn191 (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |dirProj φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [dirProj_add_eq_sub, abs_neg]
    rw [add_assoc φ, ← two_mul π, periodic_mul, add_comm (fn191 _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := mulAdd (fun θ => dirProj ψ (P θ)) ψ (fn191 (Set.range y) ψ) (fn191 (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |dirProj ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [dirProj_sub_eq_dirProj]
        exact aux432 hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, mulAdd]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem aux85 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem eq_zero_and_sum (y : V → Plane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → Plane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |dirProj φ (p (i + 1) - p i)| ≤ 2 * (fn191 (Set.range y) φ + fn191 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, fn191 (Set.range y) θ ≤ dirProj θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := zero_eq7 y
  obtain ⟨R, x2, hR⟩ := (isBounded_range2 y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have eqOptionFin : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have h6 : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [eqOptionFin, hP0], ?_, fun θ => ?_⟩
  · exact sum_mem_range_abs hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) eqOptionFin
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have h8 : ∀ q, dirProj θ q = dirProj (θ - k • (2 * π)) q := fun q => by
    simp only [dirProj, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := aux85 (Nat.cast_pos.1 hn') hk
  have h9 : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, range_le2 fun v => ?_⟩
  have h1 := dirProj_le_dirProj_add (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := dirProj_le_dirProj_add (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [h8, h8]
  linarith [(hP (i * (2 * π / n))).2 v, h9 _ ⟨v, rfl⟩, h9 _ (hP (i * (2 * π / n))).1]

end CoreLib.NSAbsSumMem.NSPred

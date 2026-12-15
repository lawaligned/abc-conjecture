module

public import Arithmetic.CoreLib.ZeroLtImpExistsMem.ExistsFintypeCardPowMul

@[expose] public section

open Finset

namespace CoreLib.MonoImpLe

open NSAbsLe2

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def ExistsFinImpLeAnd (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, ExistsZeroLtAndLe H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace ExistsFinImpLeAnd

theorem existsFin2 {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (tendstoAtTop : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, ExistsZeroLtAndLe H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : ExistsFinImpLeAnd J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), tendstoAtTop, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : ExistsFinImpLeAnd J H S T) (tendstoAtTop : J ≤ J') (hH : H ≤ H') : ExistsFinImpLeAnd J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans tendstoAtTop, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem aux229 (h : ExistsFinImpLeAnd J H S T) (h' : ExistsZeroLtAndLe H' T U) : ExistsFinImpLeAnd J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.one_le15) h'.one_le15)⟩⟩

theorem aux301 (h : ExistsFinImpLeAnd J H S T) (h' : ExistsImpEqGtDef T U) : ExistsFinImpLeAnd J H S U := by
  simpa using h.aux229 (h'.existsZero3 le_rfl)

theorem aux36 (h : ExistsFinImpLeAnd J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    ExistsFinImpLeAnd J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(ExistsImpEqGtDef.sub' g fun _ => rfl).aux229 (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, ExistsFinImpLeAnd (J i) (H i) (S i) (T i)) : ExistsFinImpLeAnd (∏ i, J i) (∏ i, H i) (aux3 S) (aux3 T) := by
  choose n R hn hS hR using h
  refine existsFin2 (fun t : ∀ i, Fin (n i) => aux3 fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨ExistsZeroLtAndLe.aux3 fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [aux3, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [aux3, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem powerOf (h : ExistsFinImpLeAnd J H S T) (n : ℕ) : ExistsFinImpLeAnd (J ^ n) (H ^ n) (powerOf n S) (powerOf n T) := by
  simpa [powerOf_eq_aux_eq] using ExistsFinImpLeAnd.aux3 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem tensorProd {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : ExistsFinImpLeAnd J H S T) (h' : ExistsFinImpLeAnd J' H' S' T') :
    ExistsFinImpLeAnd (J * J') (H * H') (tensorProd S S') (tensorProd T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine existsFin2 (fun t : Fin n × Fin n' => tensorProd (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.tensorProd (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [tensorProd, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [tensorProd, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.one_le15)

variable [Nonempty V]

theorem aux280 {A : Type} [Fintype A] [DecidableEq A] (h : ExistsImpEq S (tensorProd (allEq (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ ExistsFinImpLeAnd (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.existsZero2
  obtain ⟨R, hS, hR⟩ := h.eq_eq_eq
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, fn72 ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => zero_le17 _
  have h6 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, fn72 ((q : ℚ)⁻¹ • R a), by linarith, existsFin2 (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => fn72 ((q : ℚ)⁻¹ • R a)) (fun _ _ => zero_le17 _) (mem_univ a)
    linarith [abs_le4 ((q : ℚ)⁻¹ • R a) x]

theorem one_le_and_existsFin (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ ExistsFinImpLeAnd (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine aux280 ((ExistsImpEq.twistBy S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : ExistsImpEq (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := ExistsImpEq.existsImp_eq_gt_prod (fun _ _ => 1) hT
  exact ExistsImpEq.trans (ExistsImpEq.sub' (fun _ x => (x, ())) fun x => by simp [tensorProd]) ((ExistsImpEq.aux37 _).tensorProd h1)

theorem zero_lt_and_one (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (tendstoAtTop : (J : ℝ) ≤ Real.exp (η * m))
    (h : ExistsImpEq (powerOf m S) (tensorProd (allEq (A := Fin J) univ) (powerOf m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, ExistsFinImpLeAnd (K * Real.exp (η * n)) (H ^ n) (powerOf n S) (powerOf n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := aux280 h
  obtain ⟨H₀, x2, h₀⟩ := one_le_and_existsFin S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le x2 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := fin_mul_add_imp l m r S
  have eqGt5 : ExistsImpEqGtDef (tensorProd (powerOf r T) (powerOf l (powerOf m T))) (powerOf (l * m + r) T) :=
    ((existsImp_tensorProd2 _ _).1.trans ((existsImp_powerOf_mul_powerOf T l m).2.tensorProd (ExistsImpEqGtDef.aux37 _))).trans (powerOf_add_powerOf T _ _).2
  refine ((((h₀.powerOf r).tensorProd (h₁.powerOf l)).aux301 eqGt5).aux36 (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg tendstoAtTop l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end ExistsFinImpLeAnd

end CoreLib.MonoImpLe

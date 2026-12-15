module

public import Arithmetic.CoreLib.OrderDual.ExistsFintypeZeroCardPow

@[expose] public section

open Finset

namespace CoreLib

open NSAbsLe2

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : MemSetImp}

omit [∀ v, Fintype (X v)] in
theorem ZeroLtImpExistsMem.eq_zero98 {S : (∀ v, X v) → ℚ} (h : ZeroLtImpExistsMem O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, eqGt5⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have h6 : powerOf (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [powerOf]
  have hz := eqGt5 fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [h6] at hz
  simp only [aux7, fn15, mul_zero, powerOf, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem eq_gt_le_existsFintype {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : ZeroLtImpExistsMem O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.Le2 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      ExistsFintypeImpCardLe θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (powerOf k S) (powerOf k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := zero_le17 T
  refine ⟨r + fn72 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (MemSetImp.Le2.rescaleBy (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have h6 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (existsFintype_zero_card_pow _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((pow_le_exp_mul ht k).trans (by gcongr; linarith))
    rw [card_fin_imp_eq, Nat.cast_pow]
    refine (pow_le_exp_mul hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem Pred24.zeroLt_add {S T R : (∀ v, X v) → ℚ} (hA : Pred24 T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : ZeroLtImpExistsMem O S T) : ZeroLtImpExistsMem O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := eq_gt_le_existsFintype hT h0 h
  have hρ := zero_le17 R
  refine ZeroLtImpExistsMem.zeroLt21 hTR (r + fn72 R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + fn72 R) (by linarith)).eq_gt_and
    ((O.eq_gt_le 1).eq_gt_and (O.eq_gt_le (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := ExistsFintypeImpCardLe.aux35 (θ := θ) (acc := 0) (S := powerOf n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => eqGt8 n k S R)
    (c := fun _ => θ) (fun x => by simp [powerOf_add_eq_sum_fin_add_one, mul_sum])
    fun k => hA.existsFintype_mul_exp_mul hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (mul_le_exp_mul2 (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem integral_sum_mem {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem zeroLt_sum {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h6 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (h8 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, ZeroLtImpExistsMem O (S i) (T i)) :
    ZeroLtImpExistsMem O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, ZeroLtImpExistsMem O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ZeroLtImpExistsMem.aux280 (integral_sum_mem _ (hint _)) (by simpa using ExistsImpEq.aux37 _)
    | insert j s hj ih =>
      refine ih.trans (integral_sum_mem _ (hint _)) ?_
      have h9 : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := integral_sum_mem univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h9] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h9,
        piecewise_eq_of_notMem _ _ _ hj]
      refine Pred24.zeroLt_add ⟨fun v x => μ v x = some j, h8 j, fun x hx v fn94 => ?_⟩ (hT j).1 (hT j).2
        (integral_sum_mem _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((h8 i x hx v).symm.trans fn94))
      · exact Option.some_ne_none j (fn94.symm.trans (h6 i x hx v))
  simpa using key univ

def eqGtOneOne {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem existsImp_eqGt : ExistsImpEqGtDef (eqGtOneOne o g S) S :=
  ExistsImpEqGtDef.aux36 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [eqGtOneOne, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem one_eq9 {z : ∀ v, Option ι × A v} (h : eqGtOneOne o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun fn94 => h (ite_eq_right fun x2 => fn94 (x2 v))

theorem eqGt_eq_gt_eq (a : ∀ v, A v) : eqGtOneOne o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem zeroLt_sum_boxProd2 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, ZeroLtImpExistsMem O (S i) (T i)) : ZeroLtImpExistsMem O (∑ i, S i) (boxProd T) := by
  have hD : Integral (boxProd T) := Integral.boxProd fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ZeroLtImpExistsMem.aux280 hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => eqGtOneOne none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => eqGtOneOne (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => existsImp_eqGt.integral3 (hT i).1
  have back : ∀ i, ExistsImpEq (T i) (T' i) := fun i =>
    ExistsImpEq.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', eqGt_eq_gt_eq, Function.update_self]
  have main : ZeroLtImpExistsMem O (∑ i, S' i) (∑ i, T' i) :=
    zeroLt_sum (fun _ z => z.1) (fun i => existsImp_eqGt.integral3 (hS i))
      (fun i => ⟨hT' i, (back i).ne_zero14 (hT i).2⟩) (fun _ _ => one_eq9) (fun _ _ => one_eq9)
      fun i => ((h i).zeroLt29 (hT' i) (back i)).aux311 (hT' i) existsImp_eqGt.eq52
  refine (main.zeroLt29 hD (ExistsImpEq.sum_boxProd fun i => existsImp_eqGt.eq52)).aux311 hD ?_
  refine ExistsImpEq.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', eqGt_eq_gt_eq]

theorem zeroLt_sum_boxProd {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, ZeroLtImpExistsMem O (S i) (T i)) :
    ZeroLtImpExistsMem O (∑ i, S i) (boxProd T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := and_integral_smul (eqGt18 u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (zeroLt_sum_boxProd2 (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).smul8 q).smul8 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem zeroLt_add {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ZeroLtImpExistsMem O S (tensorProd (allEq (A := Fin J) univ) T)) (h' : ZeroLtImpExistsMem O S' (tensorProd (allEq (A := Fin J') univ) T)) :
    ZeroLtImpExistsMem O (S + S') (tensorProd (allEq (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, ZeroLtImpExistsMem O R (tensorProd (allEq (A := Fin 0) univ) T) → R = 0 := fun hR =>
    ZeroLtImpExistsMem.eq_zero98 (Subsingleton.elim (tensorProd (allEq (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := zeroLt_sum_boxProd (S := fun b => cond b S S') (T := fun b => tensorProd (allEq (A := A b) univ) T)
    (fun b => ⟨(integral_allEq_eq _).tensorProd hT, tensorProd_ne_zero (allEq_eq_ne_zero _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.zeroLt29 ((integral_allEq_eq _).tensorProd hT) (ExistsImpEqGtDef.eq52 ?_)
  obtain ⟨D, hD, hres⟩ := boxProd_eq_sum_and fun b => tensorProd (allEq (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).eq_eq_eq
  have hsplit : boxProd (fun b => tensorProd (allEq (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (ExistsImpEqGtDef.aux16 fun p : Σ b, A b => hRT p.1 p.2).trans ((existsImp_allEq_eq_allEq univ (by simp [A])).tensorProd (ExistsImpEqGtDef.aux37 T))

end OrderDual

end CoreLib

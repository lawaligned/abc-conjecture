module

public import Arithmetic.CoreLib.ZeroLtImpExistsMem.ExistsFintypeCardPowMul

@[expose] public section

open Finset

namespace CoreLib.OrderDual

open NSAbsLe2

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem existsImp_zero_imp [Nonempty V] (T : (∀ v, Y v) → ℚ) : ExistsImpEqGtDef (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [fn15]⟩

theorem existsImp_sum2 {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ} {T : ι → (∀ v, Y v) → ℚ}
    (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h : ∀ i, ExistsImpEqGtDef (S i) (T i)) :
    ExistsImpEqGtDef (∑ i, S i) (∑ i, T i) := by
  refine (ExistsImpEqGtDef.sum_boxProd (W := fun _ => Y) h).trans
    (ExistsImpEqGtDef.aux36 (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [boxProd_eq_sum_oneEq, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have arg18 : oneEqGtZeroTheorem (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold oneEqGtZeroTheorem
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [arg18]
  by_cases h0 : T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem existsFintype_mul_sum_eq {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : ExistsFintypeImpCardLe θ acc J H S T) (φ : ι → (∀ v, X' v) → ∀ v, X v)
    (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i)) (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, ExistsImpEqGtDef Q T → ExistsImpEqGtDef (∑ i, fun x => Q (φ i x) * m i x) T') :
    ExistsFintypeImpCardLe θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, W, tendstoAtTop, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) (b : ℝ) (x : ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x) * m i x| ≤ b * M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x) * m i x, c, fun x => ∑ i, W (φ i x) * w i x, tendstoAtTop,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, h6, eqGt5⟩ := (hR k).1
    refine ⟨q, hq, h6.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans h6) hM1), ?_⟩
    convert hres _ eqGt5 using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.one_le15) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]

def fn105 {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem powerOf_add_eq_sum_finset_fin_eq (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    powerOf n (S + R) = ∑ s : Finset (Fin n), fun x => fn105 s S x * fn105 sᶜ R x := by
  funext x
  simp only [powerOf, fn105, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _

theorem integral2 {n : ℕ} (s : Finset (Fin n)) {R : (∀ v, X v) → ℚ} (hR : Integral R) :
    Integral (fn105 s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [fn105, hr]⟩

theorem sum_finset_fin_abs (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(fn105 sᶜ R x : ℝ)| ≤ Real.exp (fn72 R * n) := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) fun i => |(R fun v => x v i : ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [fn105, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [abs_le4 R fun v => x v i, Real.add_one_le_exp (fn72 R)]

def Pred24 (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem Pred24.existsImp_sum_powerOf_add {T R : (∀ v, X v) → ℚ} (h : Pred24 T R) {n : ℕ} {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, ExistsImpEqGtDef (Q s) fun x => fn105 s T x * fn105 sᶜ R x) : ExistsImpEqGtDef (∑ s, Q s) (powerOf n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [powerOf_add_eq_sum_finset_fin_eq]
  refine existsImp_sum2 (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v

theorem map_eq_powerOf_eq {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    fn105 (univ.map a) S x = powerOf k S fun v j => x v (a j) := prod_map ..

theorem existsImp_fin_imp_eq_gt_eq_gt {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : ExistsImpEqGtDef Q (powerOf k T)) :
    ExistsImpEqGtDef (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * fn105 (univ.map a)ᶜ R x)
      fun x => fn105 (univ.map a) T x * fn105 (univ.map a)ᶜ R x := by
  refine (ExistsImpEqGtDef.sub' (T := tensorProd Q (fn105 (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.tensorProd (ExistsImpEqGtDef.aux37 _)).trans (ExistsImpEqGtDef.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [map_eq_powerOf_eq, tensorProd]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi

def eqGt8 (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => fn105 s S x * if s.card = k then fn105 sᶜ R x else 0

theorem powerOf_add_eq_sum_fin_add_one (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    powerOf n (S + R) x = ∑ k : Fin (n + 1), eqGt8 n k S R x := by
  simp only [powerOf_add_eq_sum_finset_fin_eq, eqGt8, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card < n + 1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]

theorem Pred24.existsFintype_mul_exp_mul [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : Pred24 T R) (hR : Integral R) {n k : ℕ}
    (hk : k ≤ n) {θ acc J H : ℝ} (hA : ExistsFintypeImpCardLe θ acc J H (powerOf k S) (powerOf k T)) :
    ExistsFintypeImpCardLe θ (acc * Real.exp (fn72 R * n)) J (H * Real.exp (fn72 R * n)) (eqGt8 n k S R) (powerOf n (T + R)) := by
  have ha : ∀ s : Finset (Fin n), ∃ a : Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs : s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := existsFintype_mul_sum_eq (T' := powerOf n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then fn105 sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (zero_le17 R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (sum_finset_fin_abs n R x)) fun Q hQ => h.existsImp_sum_powerOf_add fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← map_eq_powerOf_eq, ha s hs]
    · simp
  · split_ifs
    exacts [integral2 _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs : s.card = k
    · simpa only [ha s hs, hs, ite_true] using existsImp_fin_imp_eq_gt_eq_gt (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact existsImp_zero_imp _

theorem existsFintype_zero_card_pow [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (k : ℕ) (θ : ℝ) : ExistsFintypeImpCardLe θ 0 (Fintype.card (∀ v, X v)) (fn72 T ^ k) S (powerOf k T) := by
  classical
  have e3 : ExistsZeroLtAndLe (fn72 T ^ k) (powerOf 0 T) (powerOf k T) := ExistsZeroLtAndLe.existsZero_pow_sub_powerOf hT h0 (abs_le4 T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨ExistsImpEqGtDef.aux229 ?_ e3, fun x => ?_⟩, fun x => ?_⟩
  · refine ExistsImpEqGtDef.aux36 (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [powerOf, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := e3.one_le15
    by_cases hx : x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast : ℚ → ℝ)]

end CoreLib.OrderDual

module

public import Arithmetic.CoreLib.NSImpImp.ExistsImpEqGtPush
import Arithmetic.CoreLib.OrderDual.ZeroLtSumBoxProd

@[expose] public section

open Finset Filter

namespace CoreLib.NSImpImp

theorem eq_zero35 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : MemSetImp}
    {S : (∀ v, X v) → ℚ} (h : ZeroLtImpExistsMem O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.eq_zero98

theorem zero_lt_and_le_of_exists_le (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : MemSetImp}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def Struct15 (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    ExistsZeroLtAndLe H (fun x => fn15 (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem zeroLt_eq_gt {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : ZeroLtImpExistsMem O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ field61 : β → (∀ v, Fin n → Y v) → ℚ, powerOf n T = ∑ b, field61 b ∧ ∀ b,
      (∀ y, |(field61 b y : ℝ)| ≤ H ^ n) ∧
      Struct15 (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (field61 b) (powerOf n U)) :
    ZeroLtImpExistsMem O (fun x => B' (ev a₀ e x)) U := by
  refine ZeroLtImpExistsMem.aux423 hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := zero_lt_and_le_of_exists_le (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨x2, hβ, x3⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, tendstoAtTop, M, k, x4, eqGt5⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨field61, hT, hb⟩ := split n x2
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => aux7 (M t.1) (field61 t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => x4 (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul tendstoAtTop hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) x3)
  · refine (aux211 (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ x3)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have h6 : powerOf n (fun x => B' (ev a₀ e x)) x = powerOf n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (aux7 (M t.1) (field61 t.2) (ε x) : ℝ) =
        ∑ j, (aux7 (M j) (powerOf n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, aux7, sum_mem_eq_sum4, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [h6, hsum]
    exact eqGt5 (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem struct_sum_tensorProd_allEq {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, ExistsImpEqGtDef ((q : ℚ) • T u) U) (s : Z → P) :
    Struct15 A A' H (∑ u, T u) (tensorProd (allEq (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => fn15 (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => fn15 (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [sum_mem_eq_sum4, smul_eq_smul11, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine ExistsImpEqGtDef.aux16 fun u => (existsImp_eq_gt_push a₀ e s _).trans (ExistsImpEqGtDef.push ?_ _)
  exact ExistsImpEqGtDef.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev eqEq15 {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  boxProd fun b => tensorProd (allEq (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (fn246 S b))

omit [Nonempty P] in
theorem integral_eqEq {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (eqEq15 S N s) :=
  Integral.boxProd fun _ => (integral_allEq_eq _).tensorProd ((Integral.aux3 fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem struct_pow_sum_fin {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (h8 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // absEqDiv u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    Struct15 A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // absEqDiv u = b}, term S u.1) (powerOf n (eqEq15 S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => h8 _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // absEqDiv u = b} with hu | hu
  · rw [Fintype.sum_empty, zero_imp_eq_zero]
    exact (existsImp_zero_imp _).existsZero3 (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (struct_sum_tensorProd_allEq (U := powerOf n (fn246 S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).aux301 ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact existsImp_prod_fin_absEq ht hn u
  · refine ExistsImpEqGtDef.trans ?_ ((powerOf_tensorProd_powerOf _ _ n).2.trans ((ExistsImpEqGtDef.existsImp_boxProd (fun b =>
      tensorProd (allEq (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (fn246 S b))) b).powerOf n))
    refine ExistsImpEqGtDef.tensorProd ((existsImp_allEq_eq_allEq univ (by simpa using hN)).trans (existsImp_powerOf_allEq_eq univ n).2) ?_
    exact ExistsImpEqGtDef.sub' (fun _ a i v => a v i) fun _ => rfl

theorem zeroLt_powerOf_eqEq {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : ZeroLtImpExistsMem O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // absEqDiv u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : ZeroLtImpExistsMem O (powerOf L B) (eqEq15 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have h8 : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, x2, x3, x4⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have h6 : powerOf L B = fun x => powerOf L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [powerOf, push, ev]
  rw [h6]
  refine zeroLt_eq_gt (integral_eqEq (fun j => (hS j).1) N s) (h.powerOf L) _ _ (β := ι → Fin (L + 1)) x2
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // absEqDiv u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      struct_pow_sum_fin hn ht h8 s b (hN n hn b) ((hr' b).trans x4)⟩⟩
  · rw [term_of_powerOf_sum, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // absEqDiv u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // absEqDiv u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => abs_term_abs_le (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) x3 n

end CoreLib.NSImpImp

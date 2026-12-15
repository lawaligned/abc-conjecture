module

public import Arithmetic.CoreLib.NSExistsFinImp.TensorProdPushEq
public import Arithmetic.CoreLib.NSExistsFinImp.MulLeExpMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

namespace NSExistsFinImp

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem aux_eq_gt_eq_gt_tensorProd_eq (B : Fin j → (LabelledNetwork (2 * m * h) → Fin k → Q) → ℚ)
    (z : Pred59 m → Fin j → (LabelledNetwork (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    aux3 (X := fun _ _ => _) (fun i => tensorProdPushEq q (B i)) z =
      aux3 (X := fun _ _ => Fin k → Q) B (fun e i => (z (eqOne2 (oneDivNatDef e)) i).1 e) *
        powerOf j (fn264 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem powerOf_eq_gt_eqDef {A : Type} [DecidableEq A] (z : Pred59 m → Fin j → Bool → A) :
    powerOf j (fn264 m A) z = if ∀ e, (fun i => z (eqDefDecidableEq m e false) i e) = fun i => z (eqDefDecidableEq m e true) i e then 1
      else 0 := by
  simp only [powerOf, fn264, falseEqTrue2, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem aux413 {L : Fin 3 → (NS3 → Q) → ℚ} {e b : ℝ} (hL : Struct42 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Pred59 m → Fin j → (LabelledNetwork (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * powerOf j (tensorProdPushEq q (fn107 (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ aux25 (2 * m * h) k j A A',
        (aux3 (X := fun _ _ => _) (fun i => tensorProdPushEq q (fn246 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, eqGt5⟩ := aux294 L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if powerOf j (fn264 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (eqOne2 (oneDivNatDef e)) i).1 e else 0, fun z => ?_⟩
  have hz := eqGt5 fun e i => (z (eqOne2 (oneDivNatDef e)) i).1 e
  simp only [powerOf_eq_aux_eq j (tensorProdPushEq q _), aux_eq_gt_eq_gt_tensorProd_eq, ← powerOf_eq_aux_eq]
  by_cases h1 : powerOf j (fn264 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : powerOf j (fn264 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [powerOf_eq_gt_eqDef] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem structImp_one_eq_and {g A A' M : ℕ} {τ : Fin j → structImpFinImpFin g k} (hτ : τ ∈ aux25 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → structImpFin g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, theorem2 (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have x2 : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_struct_eq_pow, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := le_and_sum_eq (M := M) (fun p : Fin j × Struct63 g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem aux_le_exp_mul (g k j A A' : ℕ) : (#(aux25 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(aux25 g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem eq_gt_eq {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : LabelledNetwork g → A) : fn107 g B (fun e => f (x e)) = fn107 g A x := by
  simp only [fn107, hf.eq_iff]

theorem labelledNetwork_mul_imp_fin [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (LabelledNetwork (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (LabelledNetwork (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, powerOf n (fn184 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        powerOf j (tensorProdPushEq q (fn107 (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := powerOf_eq_powerOf_mul_of_exists (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (oneDivNatDef e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : powerOf n (fn184 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      powerOf n (fn107 (2 * m) (Fin ϱ → Q)) (fun e t => (x (eqOne2 e) t).1 e) *
        powerOf n (fn264 m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, powerOf_eq_aux_eq j, aux_eq_gt_eq_gt_tensorProd_eq, hr, powerOf_eq_gt_eqDef, powerOf_eq_gt_eqDef]
  congr 1
  · exact prod_congr rfl fun i _ => (eq_gt_eq f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end NSExistsFinImp

end CoreLib

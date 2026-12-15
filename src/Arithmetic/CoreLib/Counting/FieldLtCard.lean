module

public import Arithmetic.CoreLib.Counting.LatticeSystemEqGtPredMulCardMul
public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem

@[expose] public section

namespace CoreLib.Counting.NSLatticeSystem
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

variable {ι X finAbbrevEq α1 : Type} [Fintype X]

def field14 (z : X) : ℕ := Fintype.equivFin X z
lemma field_imp_injective : (field14 : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma field_lt_card (z : X) : field14 z < card X := Fin.is_lt _

def epsilonEqGt (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, Pred8 (field14 y) (a (ρ y)) (a y)

lemma sameCycle_of_epsilonEq_lt (ρ : Equiv.Perm X) : (∀ y i, epsilonEqGt ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, Pred8 (field14 y) (b (ρ y)) (b y)) ↔ b = epsilonEqGt ρ) ∧
    ∀ y z, epsilonEqGt ρ y 0 = epsilonEqGt ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := eq566 ρ⁻¹ field14 field_imp_injective field_lt_card
  have h9 : ∀ b : X → Fin 3 → ℕ, (∀ y, Pred8 (field14 y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => Pred8 (field14 (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (h9 a).2 rfl
  obtain rfl : epsilonEqGt ρ = a := (h9 _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, Pred8 (field14 y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, epsilonEqGt ρ y 1 = n → ∃ u, epsilonEqGt ρ u 1 = 0 ∧ epsilonEqGt ρ u 0 = epsilonEqGt ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold Pred8 at this
      obtain ⟨u, u1, x2, h10⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, h10.of_apply_right⟩
  refine ⟨a1, h9, fun y z h => ?_⟩
  obtain ⟨u, u1, x2, h10⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact h10.symm.trans v3

omit [Fintype X] in
lemma comp_pow_ne {μ σ : X → X} (hμ : μ.Involutive) (h6 : ∀ z, μ z ≠ z) (h8 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h6 z h.symm
  | one => exact fun z h => h8 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def fn192 (μ σ : X → X) (z : X) : F := indic (epsilonEqGt (μ ∘ σ) z 0 < epsilonEqGt (μ ∘ σ) (μ z) 0)

lemma eq_add_one_and {μ σ : X → X} (hμ : μ.Involutive) (h6 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h8 : ∀ z, σ z ≠ z)
    (z : X) : fn192 μ σ (μ z) = fn192 μ σ z + 1 ∧ fn192 μ σ (σ z) = fn192 μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := sameCycle_of_epsilonEq_lt (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, epsilonEqGt (μ ∘ σ) (μ (σ y)) 0 = epsilonEqGt (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : epsilonEqGt (μ ∘ σ) z 0 ≠ epsilonEqGt (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact comp_pow_ne hμ h6 h8 hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [fn192, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma eq_indic_eq3 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, Unary (a · i))
    (hb : ∀ i, Unary (b · i)) : DefStructImp (400 * (w + 1)) fun x =>
      indic (Pred8 e (fun i => encode fun t => b x (i, t)) fun i => encode fun t => a x (i, t)) := by
  have v : Unary fun z : ι ⊕ Unit → F => z (.inr ()) := .aux45 _
  have z : ∀ i : Fin w, Unary fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, Unary fun _ : ι ⊕ Unit → F => invFunEncodeLemma_prj w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).eq_gt_eq_gt2 (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).eq_gt_eq_gt2 (κ := ι ⊕ Unit) Sum.inl
  have test := mul_add_mul_eq_gt_eq_one v (add_eq_gt_indic (mul_add_one_eq_of_imp_fin w (B 1) z (A 1) (.const 1)) (mul_add_one_eq_of_imp_fin w (A 2) z (B 2) (.const 1)))
    (add_eq_gt_indic (mul_add_one_eq_of_imp_fin w c z (A 0) (.const 0)) (add_eq_gt_indic (mul_add_one_eq_of_imp_fin w z z (A 1) (.const 0)) (mul_add_one_eq_of_imp_fin w z z (B 2) (.const 0))))
  simp only [indic_groupRing_eq_indic] at test
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic (mul_add_one_eq_of_imp_fin w (B 0) z (A 0) (.const 0)) (Counting.NS181.mul_add_one_eq4 w (A 0) c (.const 0) v)) test)
    (fun x _ => indic (encode (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : encode (0 : Fin w → F) = 0 := by simp [encode_eq_sum_mul_prj]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, encode_invFun_eq_prj he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, eq_indic_iff_eq, Pred8]
  eta_reduce
  generalize (encode fun t => a x (0, t)) = a0, (encode fun t => a x (1, t)) = a1, (encode fun t => a x (2, t)) = a2,
    (encode fun t => b x (0, t)) = inlAbbrevFinPow, (encode fun t => b x (1, t)) = mulPowLe2, (encode fun t => b x (2, t)) = mulPow2, (u () = 1) = g
  clear test
  grind

lemma latticeSystem_eq_gt_pred [Fintype finAbbrevEq] [Fintype α1] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → finAbbrevEq → F}
    {S : (ι → F) → X → α1 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, Unary (T · z k)) (hS : ∀ z k, Unary (S · z k))
    (hr : ∀ z, Unary (r · z)) (hr' : ∀ z, Unary (r' · z)) (ho : ∀ z, Unary (o · z)) (μ σ : (ι → F) → X → X) :
    LatticeSystem (fun x => Pred34 (T x) (r x) (μ x) ∧ Pred34 (S x) (r' x) (σ x))
      (20000 * card X * (card finAbbrevEq + card α1 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = fn192 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, eq_gt_one2, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, Unary (U n · z i) := fun _ _ _ => .aux45 _
  have f1 := latticeSystem_eq_gt_pred_mul_card_mul hX.le (fun z k => (hT z k).eq_gt_eq_gt2 Sum.inl) (fun z => (hr z).eq_gt_eq_gt2 Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := latticeSystem_eq_gt_pred_mul_card_mul hX.le (fun z k => (hS z k).eq_gt_eq_gt2 Sum.inl) (fun z => (hr' z).eq_gt_eq_gt2 Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have x2 := card_mul_eq_gt fun z => add_eq_gt_indic (eq_indic_eq3 ((field_lt_card z).trans hX) (u 0 z) (u 2 z))
    (Counting.NS181.mul_add_one_eq4 w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).eq_gt_eq_gt2 Sum.inl))
  refine (LatticeSystem.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).eq_gt_and ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).eq_gt_and (LatticeSystem.ofData x2 fun _ _ => .rfl))) (fun x t => invFunEncodeLemma_prj w (epsilonEqGt (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card finAbbrevEq = k, card α1 = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := sameCycle_of_epsilonEq_lt (Function.Involutive.toPerm _ h.1.eq571 * Function.Involutive.toPerm _ h.2.eq571)
  have h9 : ∀ y i, encode (invFunEncodeLemma_prj w (epsilonEqGt (μ x ∘ σ x) y i)) = epsilonEqGt (μ x ∘ σ x) y i := fun y i => encode_invFun_eq_prj ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, fn192, eq_indic_iff_eq]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, encode (fun t => b (0, z, i, t)) = epsilonEqGt (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => encode fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (eq_invFun (e0 z i)) t, (e1 ..).trans (congrFun (eq_invFun (e0 _ i)) t),
      (e2 ..).trans (congrFun (eq_invFun (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, h9]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end CoreLib.Counting.NSLatticeSystem

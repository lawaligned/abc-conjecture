module

public import Arithmetic.CoreLib.Networks.DefTensorAddLeMax

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : ImpFintypeDecidableEq P B G)

theorem ite_eq_ite {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem ite_one_zero_eq {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem ite_zero_eq_mul {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem Eq16.aux306 [Fintype V'] {S : fn2 B Z' W' V' X'} {T : fn2 B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : Eq3 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : Eq16 S y' T y := by
  classical
  refine Eq16.y''2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.aux5 univ (L := fun v x _ => a v (x v))
    fun v _ => EqImpEqImpEq.loc2 (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, sumMul_eq_gt_mul_eq_one_zero]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem Eq16.aux212 [Nonempty Z'] {S : fn2 B Z' W' V' X'} {T : fn2 B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then sumMulSection K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    Eq16 S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← sumImp_sumMul_eq_sumMul]
  funext z w x
  simp only [h, sumImpEq, sumMulOmitFintype, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def fn225 (node : A → B) (arg65 : B → Finset M) : fn2 B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ arg65 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem ne_zero36 (node : A → B) {arg65 : B → Finset M} (h : ∀ b, (arg65 b).Nonempty) : fn225 node arg65 ≠ 0 := by
  choose z hz using h
  exact ne_zero_iff_exists.2 ⟨z, default, fun a => z (node a), by simp [fn225, hz]⟩

theorem memAnd_eqGt2 (T : fn2 B Z W V X) (node : A → B) (arg65 : B → Finset M) (y : V ⊕ A → P) :
    Eq16 (T.memAndInr node arg65) y (eqGtOne2 T (fn225 node arg65)) y :=
  Eq16.aux40 (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => ite_zero_eq_mul Iff.rfl

theorem eqGt_memAnd (T : fn2 B Z W V X) (node : A → B) (arg65 : B → Finset M) (y : V ⊕ A → P) :
    Eq16 (eqGtOne2 T (fn225 node arg65)) y (T.memAndInr node arg65) y :=
  Eq16.aux40 (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (ite_zero_eq_mul Iff.rfl).symm

theorem aux443 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {arg65 : B → Finset M} {h6 : B → Finset M'} (h : ∀ b, (arg65 b).card ≤ (h6 b).card) :
    Eq16 (fn225 node arg65) pos (fn225 node h6) pos := by
  classical
  choose j hm hj using fun b => (arg65 b).finite_toSet.exists_injOn_of_encard_le (t := (h6 b : Set M'))
    (by simpa using h b)
  refine Eq16.aux212 j (fun b => arg65 b) hj id ((Loc.aux5 univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ arg65 (node a) then (1 : ℚ) else 0) fun a _ =>
    EqImpEqImpEq.loc2 (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (Eq3.aux140 (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [sumMul_eq_gt_mul_eq_one_zero]
  simp only [fn225, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ arg65 b
  · have hz' : ∀ b, j b (z b) ∈ h6 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine ite_eq_ite ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem eq_gt_tensorProd_and {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (arg65 : B → Finset M)
    (h6 : B → Finset M') :
    Eq16 (fn225 node fun b => arg65 b ×ˢ h6 b) pos ((fn225 node arg65).tensorProd (fn225 node h6)) pos ∧
      Eq16 ((fn225 node arg65).tensorProd (fn225 node h6)) pos (fn225 node fun b => arg65 b ×ˢ h6 b) pos := by
  have key : ∀ z w w' x, (fn225 node fun b => arg65 b ×ˢ h6 b) z w x = (fn225 node arg65).tensorProd (fn225 node h6) z w' x := by
    intro z w w' x
    refine ite_one_zero_eq ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨Eq16.aux40 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    Eq16.aux40 (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def eqUnivFalse (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem eq_false_of_mem_eqUniv {b : B} {z : B → Bool} : (∀ b', z b' ∈ eqUnivFalse b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [eqUnivFalse, h]

theorem neImp_div_eq_gt (node : A → B) (pos : A → P) (b : B) :
    Eq16 (fn2.neImpEq b {a // node a = b}) (fun a => pos a) (fn225 node (eqUnivFalse b)) pos := by
  refine Eq16.aux40 (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [fn2.neImpEq, fn225, eq_false_of_mem_eqUniv, Equiv.refl_apply]
    refine ite_eq_ite (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem eqUniv_neImp_div_eq (node : A → B) (pos : A → P) (b : B) :
    Eq16 (fn225 node (eqUnivFalse b)) pos (fn2.neImpEq b {a // node a = b}) fun a => pos a := by
  classical
  refine Eq16.aux306 (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (Eq3.aux140 (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [fn2.neImpEq, fn225, eq_false_of_mem_eqUniv, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine ite_one_zero_eq ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem le63 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem eq_div_log_mul (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have powerOf : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have field51 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) field51.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ field51.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have mulPowLe2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have mulPow2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [powerOf _ _ two_pos, powerOf _ _ hk] at a1 a2
    push_cast at a2 mulPowLe2 mulPow2
    rw [Real.log_pow, Real.log_pow] at mulPowLe2 mulPow2
    push_cast at mulPow2
    exact ⟨j, a1, a2, mulPowLe2, mulPow2⟩
  refine le_antisymm (le63 (C := μ 2) fun n => ?_) (le63 (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, mulPowLe2, -⟩ := key n
    have := mul_le_mul_of_nonneg_left mulPowLe2 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, mulPow2⟩ := key n
    have := mul_le_mul_of_nonneg_left mulPow2 hc
    rw [e2] at a1 ⊢; linarith

def mapCastLEEmbLe_sup (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem mapCast_card_eq (m : B → ℕ) (b : B) : (mapCastLEEmbLe_sup m b).card = m b := by simp [mapCastLEEmbLe_sup]

theorem eq453 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {arg65 : B → Finset M} {h6 : B → Finset M'} (h : ∀ b, (arg65 b).card = (h6 b).card) :
    ψ.val (fn225 node arg65) pos = ψ.val (fn225 node h6) pos :=
  eq397 ψ (aux443 node pos fun b => (h b).le) (aux443 node pos fun b => (h b).ge)

theorem eq_sum_div_eq (node : A → B) (pos : A → P) {arg65 : B → Finset M} (hM : ∀ b, (arg65 b).Nonempty) :
    ψ.val (fn225 node arg65) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (arg65 b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((le196 ψ ?_).trans (defTensor_eq_zero ψ 1 Empty.elim).le) (zero_le29 ..)
    refine Eq16.y''2 (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.one_one fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [fn225, sumMulSection, defTensorEqGt, fn2.defTensorProdEq]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (fn225 node (mapCastLEEmbLe_sup m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → fn225 node (mapCastLEEmbLe_sup m) ≠ 0 := fun h =>
    ne_zero36 node fun b => card_pos.1 (by rw [mapCast_card_eq]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← eq397 ψ (eq_gt_tensorProd_and ..).1 (eq_gt_tensorProd_and ..).2]
    exact eq453 ψ node pos fun b => by simp [mapCast_card_eq]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    le196 ψ (aux443 node pos fun b => by simpa only [mapCast_card_eq] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := eq_div_log_mul (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, ImpFintypeDecidableEq.I, eq397 ψ (neImp_div_eq_gt node pos b) (eqUniv_neImp_div_eq node pos b)]
    congr 2
    refine eq453 ψ node pos fun b' => ?_
    rw [mapCast_card_eq, Pi.mulSingle_apply, eqUnivFalse]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (arg65 b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [eq453 ψ node pos fun b => (mapCast_card_eq (fun b => (arg65 b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem memAnd_elim_eq_add_sum_div_eq {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (arg65 : B → Finset M) (hM : ∀ b, (arg65 b).Nonempty) :
    ψ.val (T.memAndInr node arg65) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (arg65 b).card := by
  rw [eq397 ψ (memAnd_eqGt2 ..) (eqGt_memAnd ..), eqGt_elim_eq_add ψ h0 (ne_zero36 node hM), eq_sum_div_eq ψ node pos hM]

theorem zero_le9 (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (zero_le29 ..) (Real.log_pos one_lt_two).le

theorem comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (le196 ψ ?_) (Real.log_pos one_lt_two).le
  refine Eq16.y''2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.aux5 univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    EqImpEqImpEq.loc2 (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [sumMulSection, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [fn2.neImpEq, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact ite_eq_ite and_comm
  · rw [fn2.neImpEq, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem comp_eq {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (comp_le ψ b pos f) ?_
  have := comp_le ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem le166 {F : ImpZeroImp P} (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [ImpZeroImp.g, F.impFintypeDecidableEqFintypeImp _ _ fun u => isEmptyElim u, zero_div]
    exact zero_le9 ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : allEq (A := Bool) (univ : Finset A) = (fn2.neImpEq b A).fn39 (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [fn2.fn39, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [allEq, fn2.neImpEq, mem_univ, forall_const, Pi.single_eq_same]
      exact ite_eq_ite ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact defTensor_le ..

end CoreLib.Networks.NSEq3

module

public import Arithmetic.CoreLib.Counting.Lemmas3
public import Arithmetic.CoreLib.Counting.AndSupportedBetweenAddOneAnd

@[expose] public section

namespace CoreLib.Counting.boolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : AbbrevTriEq}

abbrev ImpImpImp (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (Grid x w → F) → (Grid c w → F) →
  (Grid (x + 1 - c) w → F) → GroupRing

def hat (P : ImpImpImp x w) (c : Fin (x + 1)) (X : Fin 4 → Grid x w → F) : GroupRing :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure ImpImp2 (D i : ℕ) (p : AbbrevTriEq) (x w s : ℕ) where
  P : ImpImpImp x w
  G : Bool → (Fin 4 → Grid x w → F) → GroupRing
  nonemptyFinAdd : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → Grid x w → F}
    {f : (ι → F) → Grid c w → F} {t : (ι → F) → Grid (x + 1 - c) w → F},
    (∀ k, Unary (θ · k)) → (∀ k, Unary (X · k)) → (∀ k, Unary (f · k)) → (∀ k, Unary (t · k)) →
    AndSupportedBetweenAddOneAnd D i s fun z => P c v (θ z) (X z) (f z) (t z)
  impFinImp : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → Grid x w → F}, (∀ v k, Unary (X · v k)) → fn163 s fun z => G b (X z)
  nrmLePow : ∀ b X, nrm D (G b X) ≤ 2 ^ (2 * s)
  fn103 : ∀ X, Struct6 D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma ImpImp2.andSupported_eq_gt (S : ImpImp2 D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → Grid x w → F}
    (h : ∀ v k, Unary (X · v k)) : AndSupportedBetweenAddOneAnd D i s fun z => S.G b (X z) :=
  ⟨S.impFinImp b h, fun z => ⟨(S.fn103 (X z)).f670928 (some b), S.nrmLePow ..⟩⟩

lemma sum_eq_sum_extend_zero {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → GroupRing)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_indic_not_exists]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [indic_eq_one (h y q), one_mul]

lemma sum_eq_sum_extend {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → GroupRing) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → GroupRing}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (sum_eq_sum_extend_zero e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (sum_eq_sum_extend_zero e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (sum_eq_sum_extend_zero e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_eq_sum_extend_zero e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma zero_one_eq_sum {α : Type} [Fintype α] (H : α → α → α → α → GroupRing) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : Grid c w ↪ Grid (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def upperEnd (c : Fin (x + 1)) : Grid (x + 1 - c) w ↪ Grid (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma eq574 {c : Fin (x + 1)} {q : Grid (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma upperEnd_eq {c : Fin (x + 1)} {q : Grid (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, upperEnd c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma eq_gt_extend_eq_unary {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, Unary (f · k)) (b) :
    Unary fun z => Function.extend e (f z) 0 b := Unary.unary_eq_gt (fun _ => hf _) fun _ => .const _

theorem nonempty_impImp (h : ExistsFinAdd D i p x w s) : Nonempty (ImpImp2 D i p x w s) := by
  obtain ⟨A, G, hA, hG, n746359, x2, -, supp, fn103⟩ := h
  let A' := fun c v θ X (f t : Grid (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt eq574 hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, upperEnd c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt upperEnd_eq hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (upperEnd c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => AndSupportedBetweenAddOneAnd.comp ⟨hA c v, n746359 c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => x2 b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, eq_gt_extend_eq_unary _ h3 k, eq_gt_extend_eq_unary _ h4 k]
  have := fn103 fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → Grid (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (condZeroOne v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × Grid (x + 1) w => u (condZeroOne v q.1) q.2) =
        fun q => cond q.1 (u (condZeroOne v true)) (u (condZeroOne v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [zero_one_eq_sum fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_eq_sum_extend (lo c) (upperEnd c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end CoreLib.Counting.boolImpGrid

module

public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [Convexity X] in
theorem eq295 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, inner_ z x = inner_ z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, h x hx, ← h y hy, inner__eq_inner_ y x]
  ring

theorem bigSum_sum_mem {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (bigSum s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem inclOf_eq_inclOf_eq {Y : Type} [MetricSpace Y] [MetricCone Y] [Convexity Y] {K : Set X} (hK : IsClosedConvex K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (inclOf u N) = inclOf (fun i => f (u i)) N := by
  have := hK.convexity2
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := structureEq_eq_structureEq_eq_gt _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := structureEq_eq_structureEq_eq_gt _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [inclOf, inclOf, ← e₂, e₁]

structure Struct61 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  inner__eq : ∀ z ∈ P, inner_ z x = φ z
  opposite2 : ∃ x' ∈ P, ∀ z ∈ P, inner_ z x' = -φ z

namespace Struct61
theorem aux503 (h : Struct61 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, MetricCone.Struct39 x x' z := by
  obtain ⟨x', hx', e⟩ := h.opposite2
  have cross : inner_ x x' = -nrm x ^ 2 := by rw [e x h.mem, ← h.inner__eq x h.mem, inner__eq_nrm_pow2]
  have sq : nrm x' ^ 2 = nrm x ^ 2 := by
    rw [← inner__eq_nrm_pow2, e x' hx', ← h.inner__eq x' hx', inner__eq_inner_, cross, neg_neg]
  exact ⟨x', eq_zero49 ((sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 sq) cross.le,
    fun z hz => by rw [MetricCone.Struct39, h.inner__eq z hz, e z hz, add_neg_cancel]⟩

omit [Convexity X] in
theorem struct_eq_gt_inner_ {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Struct39 n n' z) :
    Struct61 P n fun z => inner_ z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [Convexity X] in
theorem struct_eq_gt_sub {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Struct39 n n' z) :
    Struct61 P n' fun z => -inner_ z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [Convexity X] in
theorem congr (h : Struct61 P x φ) (e : ∀ z ∈ P, φ z = ψ z) : Struct61 P x ψ :=
  ⟨h.mem, fun z hz => (h.inner__eq z hz).trans (e z hz),
    h.opposite2.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [Convexity X] in
theorem eq301 (h : Struct61 P x φ) (h' : Struct61 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq295 h.mem h'.mem fun z hz => by rw [h.inner__eq z hz, h'.inner__eq z hz, e z hz]

theorem inner__add_inner__inner_ (h : Struct61 P x φ) (hu : u ∈ P) (hz : z ∈ P) : inner_ z (u ⊞₂ x) = inner_ z u + inner_ z x :=
  let ⟨_, o, k⟩ := h.aux503
  MetricCone.Struct39.inner__add_inner__inner_ o (k u hu) (k z hz)

theorem eq520 (h : Struct61 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.aux503
  MetricCone.Struct39.eq520 o (k u hu) (k u' hu')

theorem inclOf_eq_inclOf_eq_gt (h : Struct61 P x φ) {v : ℕ → X} (fn94 : ∀ i, v i ∈ P) (N : ℕ) :
    inclOf v N ⊞₂ x = inclOf (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.aux503
  inclOf_eq_inclOf_eq (f := (· ⊞₂ x)) (isClosedConvex_abs_struct o) (fun _ ha _ hb => MetricCone.Struct39.dist_dist2 o ha hb) (fun i => k _ (fn94 i)) N

variable (hP : ZeroZero P)
include hP
theorem trivObj : Struct61 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => inner__zero_eq_zero3 z, 0, hP.zero, fun z _ => by rw [inner__zero_eq_zero3, neg_zero]⟩

theorem smul (h : Struct61 P x φ) (c : ℝ≥0) : Struct61 P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.opposite2
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [inner__smul_eq_mul_inner_2, h.inner__eq z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [inner__smul_eq_mul_inner_2, e z hz, mul_neg]⟩

theorem box (h : Struct61 P x φ) (h' : Struct61 P y ψ) : Struct61 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.opposite2
  obtain ⟨y', hy', e'⟩ := h'.opposite2
  have h6 : Struct61 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.inner__eq z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.inner__add_inner__inner_ h.mem hz, h.inner__eq z hz, h'.inner__eq z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [h6.inner__add_inner__inner_ hx' hz, e z hz, e' z hz, neg_add]⟩

theorem bigSum {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, Struct61 P (v i) (χ i)) :
    Struct61 P (bigSum s v) fun z => ∑ i ∈ s, χ i z :=
  (bigSum_sum_mem (r := Struct61 P) (trivObj hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem fn162 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Struct39 n n' z) (α : ℝ) :
    Struct61 P (fn162 n n' α) fun z => α * inner_ z n := by
  refine (((struct_eq_gt_inner_ hn hn' h).smul hP _).box hP ((struct_eq_gt_sub hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem eq532 (h : Struct61 P x φ) (h' : Struct61 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.eq520 (hP.box u hu x h.mem) hu', eq70 (u ⊞₂ x) u', ← h.eq520 hu' hu, eq70 u' u,
    h'.eq520 (hP.box u hu u' hu') h.mem]
end Struct61

end CoreLib.ModP

module

public import Arithmetic.CoreLib.Networks.AbsEqVariable
import Arithmetic.CoreLib.Networks.NonemptyAndSetPlaneOfExistsMem
import Arithmetic.CoreLib.Networks.LeAddCardMul
import Arithmetic.CoreLib.Networks.DefSumPowerOfLeMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def convexHullRangeDef (y : V → Plane) : Set Plane := convexHull ℝ (Set.range y)

def subset_convexHullDefSet (y : V → Plane) (v : V) : convexHullRangeDef y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def NonemptyAndIsCompact (R : Set Plane) (K : B → Set Plane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def And2 (F : Flat) {R : Set Plane} {G : ℝ} (K : B → Set Plane) (ψ : ImpFintypeDecidableEq R B G) : Prop :=
  ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : Plane) ∈ K b) → ψ.I b pos ≤ mul6 (K b)

def fn257 (F : Flat) (T : fn2 B Z W V X) (y : V → Plane) (K : B → Set Plane) : ℝ :=
  sInf {r | ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y), And2 F K ψ ∧ r = ψ.val T (subset_convexHullDefSet y)}

variable (F : Flat) {T : fn2 B Z W V X} {y : V → Plane}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem range_comp_div_eq {R : Set Plane} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = absEqVariable node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem and_eq_gt_convexHull {R : Set Plane} {G : ℝ} (hG : 0 < G) {ψ : ImpFintypeDecidableEq R B G} (h : ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ mul6 (absEqVariable node (Subtype.val ∘ pos) b)) :
    And2 F (fun b => convexHull ℝ (absEqVariable node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have h6 : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (absEqVariable node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h8 := NSEq7.le_mul_add_sub hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [range_comp_div_eq] at h8
  linarith [hI b]

theorem And2.fintypeImp_tov412880_comp_eq {R : Set Plane} {G : ℝ} (hG : 0 < G) {K : B → Set Plane} {ψ : ImpFintypeDecidableEq R B G} (h : And2 F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : Plane) ∈ K (node a)) :
    FintypeImpFinsetImpMemAnd F.toImpZeroImp T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => mul6 (K b) := by
  intro M _ arg65 u θ h6
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.defTensor_le _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.memAnd_elim_eq_add_sum_div_eq hG h0 y node pos arg65 (NSEq7.nonempty3 h6)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem And2.mono {R : Set Plane} {G : ℝ} (hG : 0 < G) {K K' : B → Set Plane} {ψ : ImpFintypeDecidableEq R B G} (h : And2 F K ψ)
    (hK : NonemptyAndIsCompact R K) (hK' : NonemptyAndIsCompact R K') (h14 : ∀ b, K b ⊆ K' b) : And2 F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := nonempty_and_set_plane (hK b).2.1.isBounded (hK b).1 hε
  have h6 : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have h8 := NSEq7.le_mul_add_sub hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => h14 b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at h8
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem and_le {R : Set Plane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → ImpFintypeDecidableEq R B G)
    (hΨ : ∀ i, (Ψ i).ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id) {K : B → Set Plane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : Plane) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ mul6 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : ImpFintypeDecidableEq R B G, And2 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := ImpFintypeDecidableEq.aux363 hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem one_div_add_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem le_subsetConvex {K : B → Set Plane} {ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y)} (h : And2 F K ψ) :
    fn257 F T y K ≤ ψ.val T (subset_convexHullDefSet y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.zero_le29 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem nonemptyAnd_convexHull_eq_gt [Nonempty V] : NonemptyAndIsCompact (convexHullRangeDef y) fun _ : B => convexHullRangeDef y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty4 (hy : 0 < Flat.halfPerimeter y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, halfPerimeter_eq_gt_eq_zero] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem comp_le_halfPerimeter (pos : A → convexHullRangeDef y) : F.g (Subtype.val ∘ pos) ≤ Flat.halfPerimeter y := by
  rw [NSEq7.eq_eq_mul, ← halfPerimeter_eq_mul_range2]
  exact halfPerimeter_le_halfPerimeter _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.halfPerimeter y)
include h0 hy

private theorem impFintype_tov412880_and_subsetConvex (node : A → B) (pos : A → convexHullRangeDef y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, FintypeImpFinsetImpMemAnd F.toImpZeroImp (T.powerOf n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y), ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id ∧ ψ.val T (subset_convexHullDefSet y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := nonempty4 hy
  impFintype_and_le_and_div_eq_gt F.toImpZeroImp Subtype.val hy (fun _ _ _ => comp_le_halfPerimeter F) h0 (subset_convexHullDefSet y) node pos s r h

private theorem and15 {K : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) :
    ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y), And2 F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → convexHullRangeDef y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := NSEq7.zero_le_and_fintype F.toImpZeroImp T y c
  obtain ⟨ψ, hψ, -, hI⟩ := impFintype_tov412880_and_subsetConvex F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have h6 : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h8 := NSEq7.le_mul_add_sub hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := zero_le_mul (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem aux291 {K : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) :
    ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y), And2 F K ψ ∧ ψ.val T (subset_convexHullDefSet y) = fn257 F T y K := by
  obtain ⟨h9, x2⟩ := and15 F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y), And2 F K ψ ∧
      ψ.val T (subset_convexHullDefSet y) < fn257 F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y),
      And2 F K ψ ∧ r = ψ.val T (subset_convexHullDefSet y)}) ⟨_, h9, x2, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ h10 using hseq
  obtain ⟨ψ, hψ, hle⟩ := and_le F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (subset_convexHullDefSet y)
    (s := fn257 F T y K) fun ε hε => (one_div_add_one hε).mono fun i hi => by linarith [h10 i]
  exact ⟨ψ, hψ, hle.antisymm (le_subsetConvex F hψ)⟩

theorem le208 {K K' : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) (hK' : NonemptyAndIsCompact (convexHullRangeDef y) K')
    (h : ∀ b, K b ⊆ K' b) : fn257 F T y K' ≤ fn257 F T y K := by
  obtain ⟨ψ, hψ, h10⟩ := aux291 F h0 hy hK
  exact h10 ▸ le_subsetConvex F (hψ.mono F hy hK hK' h)

theorem eq_zero_or_eq_one_and_powerOf {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.powerOf ν).fn39 u θ ≠ 0 ∧
    ν * (fn257 F T y (fun _ => convexHullRangeDef y) - ε) ≤ F.val (defSumLogStruct ((T.powerOf ν).fn39 u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := nonempty4 hy
  have x3 := NSEq7.defSum_powerOf_le_mul F.toImpZeroImp y fun ν hν u θ hθ h6 => (hcon ν hν u θ hθ h6).le
  let pos : B × V → convexHullRangeDef y := fun a => subset_convexHullDefSet y a.2
  obtain ⟨ψ, hψ, h10, hI⟩ := impFintype_tov412880_and_subsetConvex F h0 hy Prod.fst pos fun n =>
    NSEq7.fintypeImp_eq_gt2 F.toImpZeroImp y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (subset_convexHullDefSet y) pos ▸ comp_le_halfPerimeter F (Sum.elim (subset_convexHullDefSet y) pos)) (x3 n)
  have h14 : ∀ b, absEqVariable Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := and_eq_gt_convexHull F hy hψ Prod.fst_surjective pos fun b => by
    rw [h14, ← halfPerimeter_eq_mul_range2]
    exact hI b
  simp only [h14] at hadm
  have hle : fn257 F T y (fun _ => convexHullRangeDef y) ≤ ψ.val T (subset_convexHullDefSet y) := le_subsetConvex F hadm
  linarith

private theorem nonemptyAnd_convexHull_and_subset {L : B → Set Plane} (hL : NonemptyAndIsCompact (convexHullRangeDef y) L) (f3 : ℕ → B → Set Plane)
    (hKs : ∀ i, NonemptyAndIsCompact (convexHullRangeDef y) (f3 i)) (hsub : ∀ i b, f3 i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, fn257 F T y (f3 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, mul6 (f3 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, NonemptyAndIsCompact (convexHullRangeDef y) K ∧ (∀ b, K b ⊆ L b) ∧ fn257 F T y K ≤ s ∧ ∑ b, mul6 (K b) ≤ m := by
  choose K hK x3 using fun b => NSEq7.nonempty_and_isCompact_and (hyperfilter ℕ) (hL b).2.1 (fun i => f3 i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ h10 using fun i => aux291 F h0 hy (hKs i)
    refine (and_le F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (subset_convexHullDefSet y) (s := s) fun ε hε => (one_div_add_one hε).mono fun i hi => by
        linarith [h10 i, hs i]).elim fun ψ hψ => (le_subsetConvex F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [x3 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := NSEq7.le_add_card_mul hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := mul_le_mul_add (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, x4⟩ := ((one_div_add_one hδ).and (eventually_all.2 fun b => x3 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => mul_le_mul_add (hKs i b).2.1.isBounded hδ.le (x4 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem sum_mul_le_sum_of_exists : ∃ K : B → Set Plane, NonemptyAndIsCompact (convexHullRangeDef y) K ∧
    fn257 F T y K ≤ fn257 F T y (fun _ => convexHullRangeDef y) ∧ ∀ K' : B → Set Plane, NonemptyAndIsCompact (convexHullRangeDef y) K' →
      fn257 F T y K' ≤ fn257 F T y (fun _ => convexHullRangeDef y) → ∑ b, mul6 (K b) ≤ ∑ b, mul6 (K' b) := by
  have hV := nonempty4 hy
  let D : Set ℝ := {r | ∃ K : B → Set Plane, NonemptyAndIsCompact (convexHullRangeDef y) K ∧
    fn257 F T y K ≤ fn257 F T y (fun _ => convexHullRangeDef y) ∧ r = ∑ b, mul6 (K b)}
  have h6 : D.Nonempty := ⟨_, _, nonemptyAnd_convexHull_eq_gt, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => zero_le_mul (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt h6
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose f3 hKs hΦ hsum using hr
  obtain ⟨K, hK, -, h14, hKV⟩ := nonemptyAnd_convexHull_and_subset F h0 hy nonemptyAnd_convexHull_eq_gt f3 hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, h14, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem add_le_of_exists : ∃ K : B → Set Plane, NonemptyAndIsCompact (convexHullRangeDef y) K ∧
    fn257 F T y K = fn257 F T y (fun _ => convexHullRangeDef y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set Plane,
      NonemptyAndIsCompact (convexHullRangeDef y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (mul6 (K b) - mul6 (K' b)) →
      fn257 F T y K + θ ≤ fn257 F T y K' := by
  have hV := nonempty4 hy
  obtain ⟨K, hK, hΦ, h14⟩ := sum_mul_le_sum_of_exists F h0 hy
  refine ⟨K, hK, hΦ.antisymm (le208 F h0 hy hK nonemptyAnd_convexHull_eq_gt fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose f3 hKs hsub x3 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, h15, hV'⟩ := nonemptyAnd_convexHull_and_subset F h0 hy hK f3 hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, mul6 (K b) - δ) fun i => by
      have h := x3 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h14 K' hK' (h15.trans hΦ)]

private theorem pos_le_mul_add {K P : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) {c : B → Plane} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      FintypeImpFinsetImpMemAnd F.toImpZeroImp (T.powerOf n) y node (c ∘ node) (n * C) 0) (h11 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, NSEq7.fn178 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y), ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id ∧
      ψ.val T (subset_convexHullDefSet y) ≤ (1 - τ) * fn257 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → convexHullRangeDef y), (∀ a, (pos a : Plane) ∈ P b) →
        ψ.I b pos ≤ mul6 (P b) + η := by
  classical
  obtain ⟨h9, x2, h10⟩ := aux291 F h0 hy hK
  choose S hS hSK hV using fun b => nonempty_and_set_plane (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : Plane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let f4 : (Σ b, S b) → convexHullRangeDef y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → convexHullRangeDef y := fun a => ⟨NSEq7.fn178 (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) h11 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := impFintype_tov412880_and_subsetConvex F h0 hy Sigma.fst pos₁ (s := (1 - τ) * fn257 F T y K + τ * C)
    (r := fun b => (1 - τ) * mul6 (K b)) fun n => by
      have h := NSEq7.fintypeImp_tov412880_eq_gt (x2.fintypeImp_tov412880_comp_eq F hy (NSEq7.powerOf_ne_zero h0 n) (subset_convexHullDefSet y) Sigma.fst f4 hmem)
        (hC _ Sigma.fst n) h11 hτ1
      rw [h9.pow, h10, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have h6 : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      NSEq7.fn178 (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have h8 := NSEq7.le_mul_add_sub hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, NSEq7.mul_eq_one_sub (S b).finite_toSet.isBounded (hS b) _ hτ1] at h8
  nlinarith [hI b, hV b, mul_nonneg h11 hη.le]

private theorem le_one_sub_mul_add_mul {K P : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) {c : B → Plane} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      FintypeImpFinsetImpMemAnd F.toImpZeroImp (T.powerOf n) y node (c ∘ node) (n * C) 0) (h11 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, NSEq7.fn178 (c b) τ '' K b ⊆ P b) :
    fn257 F T y P ≤ (1 - τ) * fn257 F T y K + τ * C := by
  choose Ψ hΨ h10 hI using fun i : ℕ =>
    pos_le_mul_add F h0 hy hK hc hC h11 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := and_le F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (one_div_add_one hε).mono fun i hi => by linarith [hI i b A pos hp])
    (subset_convexHullDefSet y) fun ε hε => Eventually.of_forall fun i => (h10 i).trans (le_add_of_nonneg_right hε.le)
  exact (le_subsetConvex F hψ).trans hle

theorem finset_plane_nonempty_and {K : B → Set Plane} (hK : NonemptyAndIsCompact (convexHullRangeDef y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset Plane, (∀ b, (S b).Nonempty ∧ (S b : Set Plane) ⊆ K b) ∧
      fn257 F T y (fun b => convexHull ℝ (S b : Set Plane)) ≤ fn257 F T y K + ε := by
  choose c hc x3 using fun b => NSEq7.nonempty_and_set_plane_of_exists_mem (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, x4, hC⟩ := NSEq7.zero_le_and_fintype F.toImpZeroImp T y c
  have h14 : 0 < C + ε := by positivity
  have h11 : 0 < ε / (C + ε) := div_pos hε h14
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h14).2 (le_add_of_nonneg_left x4)
  choose S hS hSK x5 using fun b => x3 b _ h11 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (le_one_sub_mul_add_mul F h0 hy hK hc hC h11.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) x5).trans ?_⟩
  obtain ⟨ψ, -, h10⟩ := aux291 F h0 hy hK
  have hΦ : 0 ≤ fn257 F T y K := h10 ▸ ψ.zero_le29 _ _
  have x6 := div_mul_cancel₀ ε h14.ne'
  nlinarith [mul_nonneg h11.le hΦ, mul_pos h11 hε]
end

end CoreLib.Networks

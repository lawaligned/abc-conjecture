module

public import Arithmetic.CoreLib.ModularVal
import Arithmetic.CoreLib.NSEq.SupEqGtOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace ModularVal
variable {L : Type*} [Lattice L] [ModularVal L]
theorem isModularLattice : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := modular (x ⊔ y) z
  have e₂ := modular y z
  have e₃ := modular x (y ⊓ z)
  have e₄ := modular x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) isModularLatticeInst : IsModularLattice L := isModularLattice
theorem le79 {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem eq179 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem zero_le_rel (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (le79 inf_le_left)
theorem rel_eq_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [modular a b]
theorem rel2 {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem le161 {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (eq179 inf_le_left (sub_nonpos.1 h))
theorem rel_le_rel7 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_sub, rel_eq_sub]; exact sub_le_sub_right (le79 (sup_le_sup_right h b)) _
theorem rel_le_rel3 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (le79 (inf_le_inf_left a h)) _
theorem rel_le_rel2 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := rel_le_rel7 (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem rel_le_rel4 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := rel_le_rel3 a (le_sup_left : b ≤ b ⊔ c)
  rwa [rel_eq_sub, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← rel_eq_sub] at this
theorem rel_le_rel_add_rel (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := rel_le_rel2 b c a
  have h₂ := le79 (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem rel_le_rel_add4 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := rel_le_rel_add_rel (a ⊔ a') (b ⊔ a') b
  have h₁ := rel_le_rel4 a b a'
  have h₂ := rel_le_rel4 a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem rel_le_rel_add_rel4 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := rel_le_rel_add_rel a (a ⊓ b') (b ⊓ b')
  have h₁ := rel_le_rel2 a b b'
  have h₂ := rel_le_rel2 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem spread_eq_rel_add (a b : L) : spread a b = rel a b + rel b a := by
  rw [rel_eq_sub a b, rel, spread, inf_comm b a]; ring
theorem zero_le_spread2 (a b : L) : 0 ≤ spread a b := sub_nonneg.2 (le79 inf_le_sup)
theorem spread_eq_sub {a b : L} (h : a ≤ b) : spread a b = val b - val a := by rw [spread, sup_eq_right.2 h, inf_eq_left.2 h]
theorem sub_eq_rel_sub (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_sub_abs_le3 (a b : L) : |val a - val b| ≤ spread a b := by
  rw [spread_eq_rel_add, sub_eq_rel_sub, abs_le]; constructor <;> linarith [zero_le_rel a b, zero_le_rel b a]
theorem spread_le_spread7 (a b c : L) : spread (a ⊔ c) (b ⊔ c) ≤ spread a b := by
  rw [spread_eq_rel_add, spread_eq_rel_add]; exact add_le_add (rel_le_rel4 ..) (rel_le_rel4 ..)
theorem spread_le_spread4 (a b c : L) : spread (a ⊓ c) (b ⊓ c) ≤ spread a b := by
  rw [spread_eq_rel_add, spread_eq_rel_add]; exact add_le_add (rel_le_rel2 ..) (rel_le_rel2 ..)
theorem rel_le_rel6 {L' : Type*} [Lattice L'] [ModularVal L'] {f : L → L'} (hf : Monotone f)
    (fn94 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, fn94, ← fn94 (a ⊓ b)]; exact sub_le_sub_left (le79 (hf.map_inf_le a b)) _
theorem spread_le_spread5 {L' : Type*} [Lattice L'] [ModularVal L'] {f : L → L'} (hf : Monotone f)
    (fn94 : ∀ a, val (f a) = val a) (a b : L) : spread (f a) (f b) ≤ spread a b := by
  rw [spread_eq_rel_add, spread_eq_rel_add]; exact add_le_add (rel_le_rel6 hf fn94 a b) (rel_le_rel6 hf fn94 b a)
theorem spread_eq_zero (a : L) : spread a a = 0 := by simp [spread]
theorem spread_eq_spread2 (a b : L) : spread a b = spread b a := by rw [spread, spread, sup_comm, inf_comm]
theorem le_add18 (a b c : L) : spread a c ≤ spread a b + spread b c := by
  simp only [spread_eq_rel_add]; linarith [rel_le_rel_add_rel a b c, rel_le_rel_add_rel c b a]
theorem eq345 {a b : L} (h : spread a b = 0) : a = b := by
  rw [spread_eq_rel_add] at h
  exact le_antisymm (le161 (by linarith [zero_le_rel b a])) (le161 (by linarith [zero_le_rel a b]))
@[reducible] def distEqSpread : MetricSpace L where
  dist := spread
  dist_self := spread_eq_zero
  dist_comm := spread_eq_spread2
  dist_triangle := le_add18
  eq_of_dist_eq_zero := eq345
private theorem rel_eq_sub2 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem rel_le_spread (a b : L) : rel a b ≤ spread a b := by linarith [spread_eq_rel_add a b, zero_le_rel b a]
private theorem isLUB_and_isLUB {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a struct3 hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, struct3 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', h8, h₁, h₂⟩ := hs e he _ (struct3 (n + 1))
      exact ⟨e', h8, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (le79 hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have h9 : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => le79 (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => le161 (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => le161 (ge_of_tendsto' h0 fun n => ?_)⟩, h9 ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (struct3 n)
    calc rel x b ≤ rel e (a n) := (rel_le_rel3 x (hab n)).trans (rel_le_rel7 h₁ _)
      _ ≤ M - val (a n) := (rel_eq_sub2 h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (rel_le_rel3 b (hy (struct3 n))).trans (by rw [rel_eq_sub2 (hab n), h9])
private theorem isLUB_range_and_le (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (rel_le_rel3 (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [rel_eq_sub, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have h6 : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, fn94⟩ := isLUB_and_isLUB (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, h6⟩
  refine ⟨b, ?_, fn94.2 h6⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem tendsto_eq_gt_spread_atTop_zero (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → spread (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => spread (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    isLUB_range_and_le _ (by positivity) fun k =>
      (rel_le_spread ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb fn94 using hb
  have h6 : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_sub_abs_le3 (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [le79 (h6 n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => zero_le_spread2 ..) (fun n => ?_) h0⟩
  have h₁ := le_add18 (u n) (b n) x
  rw [spread_eq_sub (h6 n), spread_eq_spread2 (b n), spread_eq_sub (hx n)] at h₁
  linarith [fn94 n]
theorem completeSpace2 : @CompleteSpace L (distEqSpread (L := L)).toUniformSpace := by
  let := distEqSpread (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := tendsto_eq_gt_spread_atTop_zero u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem isLUB3 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := isLUB_and_isLUB hs ne hb
@[reducible] private def aux44 : ModularVal Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  modular a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [modular (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem isGLB_isGLB {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, fn94⟩ := @isLUB3 Lᵒᵈ _ aux44 s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => le79 (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (fn94.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem aux363 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, spread (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => spread (a n) b) atTop (𝓝 0) := by
  let := distEqSpread (L := L)
  have := completeSpace2 (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem le160 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => spread (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => spread (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le161 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := rel_le_rel_add_rel x (a i) y
  have h₂ := (rel_le_rel7 hi y).trans (rel_le_spread ..)
  linarith [rel_le_spread x (a i), spread_eq_spread2 x (a i)]
theorem isLUB2 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := isLUB3 mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => le79 le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem isGLB2 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @isLUB2 Lᵒᵈ _ aux44 _ s
def absExistsZero (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, spread a b < ε}
theorem subset_absExists (s : Set L) : s ⊆ absExistsZero s := fun a ha ε hε => ⟨a, ha, by rwa [spread_eq_zero]⟩
theorem absExists_eq_absExists (s : Set L) : absExistsZero (absExistsZero s) = absExistsZero s := by
  refine (subset_absExists _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [le_add18 a b c]⟩
theorem supClosed_absExists {s : Set L} (h : SupClosed s) : SupClosed (absExistsZero s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := spread_le_spread7 b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [le_add18 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), spread_le_spread7 a a' b]
theorem infClosed_absExists {s : Set L} (h : InfClosed s) : InfClosed (absExistsZero s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := spread_le_spread4 b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [le_add18 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), spread_le_spread4 a a' b]
end ModularVal

namespace ValLattice
@[reducible] def eqSSupEq (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ModularVal L] (h : val (⊥ : L) = 0) :
    ValLattice L where
  __ := i
  __ := j
  sSup s := (ModularVal.isLUB2 s).choose
  sInf s := (ModularVal.isGLB2 s).choose
  isLUB_sSup s := (ModularVal.isLUB2 s).choose_spec
  isGLB_sInf s := (ModularVal.isGLB2 s).choose_spec
  toModularVal := v
  val_bot := h
variable {L : Type*} [ValLattice L]
theorem zero_le28 (a : L) : 0 ≤ val a := val_bot (L := L) ▸ ModularVal.le79 bot_le
theorem le_totalOf2 (a : L) : val a ≤ totalOf L := ModularVal.le79 le_top
theorem zero_le_totalOf : 0 ≤ totalOf L := zero_le28 ⊤
theorem eq_bot6 {a : L} (h : val a ≤ 0) : a = ⊥ := (ModularVal.eq179 bot_le (by rwa [val_bot])).symm
theorem eq_top6 {a : L} (h : totalOf L ≤ val a) : a = ⊤ := ModularVal.eq179 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUB_range_eq_gt_iSup (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, fn94⟩ := ModularVal.isLUB3 h.directedOn_range (Set.range_nonempty a)
    ⟨totalOf L, Set.forall_mem_image.2 fun x _ => le_totalOf2 x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at fn94
theorem isGLB_range_eq_gt (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, fn94⟩ := ModularVal.isGLB_isGLB h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => zero_le28 x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at fn94
omit [Nonempty ι] in
private theorem le_zero4 {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem iSup_eq_iSup {L' : Type*} [ValLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (fn94 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := isLUB_range_eq_gt_iSup h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (ModularVal.eq179 hf.le_map_iSup (sub_nonpos.1 (le_zero4 hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (ModularVal.le79 (le_iSup (fun i => f (a i)) i)) _).trans (fn94 _ _ (le_iSup a i))
private theorem iInf_eq_iInf2 {L' : Type*} [ValLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (fn94 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := isGLB_range_eq_gt h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine ModularVal.eq179 hf.map_iInf_le (sub_nonpos.1 (le_zero4 hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (ModularVal.le79 (iInf_le (fun i => f (a i)) i)) _).trans (fn94 _ _ (iInf_le a i))
theorem iSup_eq_iSup3 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine iSup_eq_iSup (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ModularVal.rel_le_rel2 x y b
  rw [ModularVal.rel_eq_sub2 (inf_le_inf_right b hxy), ModularVal.rel_eq_sub2 hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem iInf_eq_iInf5 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine iInf_eq_iInf2 (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ModularVal.rel_le_rel4 x y b
  rw [ModularVal.rel_eq_sub2 (sup_le_sup_right hxy b), ModularVal.rel_eq_sub2 hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem iSup_eq_iSup4 {L' : Type*} [ValLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (fn94 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := iSup_eq_iSup hf fn94 h
theorem iInf_eq_iInf3 {L' : Type*} [ValLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (fn94 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := iInf_eq_iInf2 hf fn94 h
end Directed
theorem tendsto_eq_gt_atTop_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ModularVal.le79 (h hij)) (isLUB_range_eq_gt_iSup h.directed_le)
theorem tendsto_eq_gt_atTop_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ModularVal.le79 (h hij)) (isGLB_range_eq_gt h.directed_ge)
theorem iSup_lt_sup_add {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (isLUB_range_eq_gt_iSup mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [ModularVal.le79 hle]⟩
theorem inf_lt_iInf_add {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (isGLB_range_eq_gt anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [ModularVal.le79 hle]⟩
theorem le_and_tendsto_eq_gt_one_sub {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_eq_gt_atTop_iSup (a := fun n => (c n).1) h).sub_const _⟩
theorem le_and_tendsto_eq2 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_eq_gt_atTop_iInf (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def eqOneSub (b a : L) : ModularVal (Set.Icc b a) where
  val c := val c.1 - val b
  modular c d := by
    have := ModularVal.modular c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (ModularVal.strict (L := L) h) _
  up c h _ := le_and_tendsto_eq_gt_one_sub c h
  down c h _ := le_and_tendsto_eq2 c h
instance valLatticeIccInst (b a : L) [Fact (b ≤ a)] : ValLattice (Set.Icc b a) :=
  @eqSSupEq (Set.Icc b a) _ _ (eqOneSub b a) (sub_self (val b))
theorem eq_one_sub {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end ValLattice

theorem sup_eq_gt_one_sup_eq_gt {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := NSEq25.sup_eq_gt_one hx hy s t

end CoreLib

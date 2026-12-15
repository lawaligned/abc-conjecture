module

public import Arithmetic.CoreLib.ModP.PredOneIffMapEnd

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {I : Type} [Fintype I]

def fn167 (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem inter_icc_finite {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (fn167 Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, fn94⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← fn94]; gcongr
  · rw [← fn94]; gcongr
  · simp only [← fn94]; field_simp; ring

theorem le_one_and_sum (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (ModularVal.le79 (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have h6 := ValLattice.isGLB_range_eq_gt (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at h6
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := h6.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [ModularVal.le79 (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem ImpIdemMul.abs_exists_mem_le (F : ImpIdemMul M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.eq_bot5 (by simp), ValLattice.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.union_le_add _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def Struct7.fn45 {e : ProjLine.OppositePair M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : Struct7 e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem aux467 (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : ProjLine.OppositePair M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : Struct7 e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.fn45 Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, x2, h⟩ := le_one_and_sum (α.aux11 ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (ModularVal.le79 (ImpIdemMul.le227 ?_)) ((C.abs_exists_mem_le h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.memIccSub k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.inter_eq_sub (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (ModularVal.le79 (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : RFiltration.Opposite α α')
theorem zero_lt_pow2 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem mulPow_step_eq_aux (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (mulPowDefOppositePairSub p h j θ ϱ).z.step u = (α.aux11 ϱ).step ((u - θ) / p ^ j) := by
  have hp := zero_lt_pow2 p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [mulPow_eq_mul_pow_ge_zero_pow, fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le, RFiltration.aux_step_eq_le, RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace Struct7
variable {e : ProjLine.OppositePair M} {ϱ : ℕ} {Γ : Set ℝ} (C : Struct7 e α α' ϱ Γ I)
theorem struct_mulPow_eq_gt (h₁ : RFiltration.Pred64 e.z e.z' α) (h₂ : RFiltration.Pred64 e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : fn167 (p ^ j) θ ⊆ Γ) :
    C.Struct41 (mulPowDefOppositePairSub p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := zero_lt_pow2 p j
  refine C.struct15 (fun u => ?_)
    (C.predPred _ (pred_mulPow_and_pred h j θ ϱ e.opposite2 h₁ h₂).2 (pred_mulPow_and_pred_mulPow h j θ ϱ).2)
  rw [mulPow_step_eq_aux h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem aux25 {S : M.Sub Unit} (hS : RFiltration.Pred37 e.z e.z' S) : C.Pred51 C.m S := fun n =>
  pred_oneComap_oneComap.1 (pred_one_iff_mapEnd.2 (C.pred5 n S hS))
theorem struct_eq_gt3 {c : ProjLine.OppositePair M} {cs : ℤ → ProjLine.OppositePair M} (hc : AndStepEq e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.Struct41 (cs (C.m k)) (f (C.m k))) : C.Struct41 c fun k => f (C.m k) k := fun a =>
  ⟨C.eq_abs_mem (C.aux25 (hc.pred5.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.eq79, (hc.eq _ a).1, (hf k a).1],
    C.eq_abs_mem (C.aux25 (hc.pred5.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.eq79, (hc.eq _ a).2, (hf k a).2]⟩
end Struct7

def fn67 (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem mul_add_eq_mul (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem zero_le_and_lt {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ fn67 r θ b ∧ fn67 r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem mul_add_eq_mul_add {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + fn67 r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [mul_add_eq_mul, fn67, min_eq_left (by omega)]
theorem mul_add_zero_eq {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + fn67 r 0 b :=
  mul_add_eq_mul_add (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem fract_lt_and_le {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : fn67 r θ b < fn67 r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < fn67 r θ b' := by unfold fn67 at h ⊢; omega
  have h₂ : fn67 r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(fn67 r θ b' - θ) / r, ?_, ?_, fn67 r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem fract_sub_div_le {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : fn67 r θ b' ≤ fn67 r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ fn67 r θ b' := by
    rw [fn67, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace Struct7
variable {e : ProjLine.OppositePair M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : Struct7 e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem mem13 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.fn45 Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem mul_le_mul_of_not_mem_eq (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (h6 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, fn167 (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.fn45 Γ₀ δ, ∀ l, C.m l = C.m k →
      fn67 r' (θ' (C.m l)) (N * C.a l) ≤ fn67 r' (θ' (C.m k)) (N * C.a k) →
      fn67 r (θ (C.m l)) (N * C.a l) ≤ fn67 r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, fn94⟩ := fract_lt_and_le hr lt
  refine C.mem13 hN (le_trans (by positivity) hδ) h₁ (by linarith [fract_sub_div_le hr' (h6 _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← fn94]; field_simp; ring
theorem mul_add_eq_mul_add_mul (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : fn167 N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.fn45 Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + fn67 r θ (N * C.a k) := by
  refine mul_add_eq_mul_add (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.mem13 hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem abs_pow_mul_abs (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := zero_lt_pow2 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.memIccSub k).1, (C.memIccSub k).2]
theorem struct_mulPow_add_zero (h₁ : RFiltration.Pred64 e.z e.z' α) (h₂ : RFiltration.Pred64 e.z e.z' α') (f i : ℕ)
    (hΓ : fn167 (p ^ (f + i)) 0 ⊆ Γ) : C.Struct41 (mulPowDefOppositePairSub p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + fn67 (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.struct_mulPow_eq_gt h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← mul_add_zero_eq (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end Struct7
theorem div_pow_le (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem pow_zero_subset_pow (p f i : ℕ) : fn167 (p ^ f) 0 ⊆ fn167 (p ^ (f + i)) 0 := by
  rintro t ⟨v, fn94⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← fn94]; ring
end CoreLib.ModP.NSImpIdemMul

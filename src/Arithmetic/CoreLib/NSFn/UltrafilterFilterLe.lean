module

public import Arithmetic.CoreLib.DegreeFn.MonotoneMulLog

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

structure UltrafilterFilterLe where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoAtTop2 : Tendsto u 𝒰 atTop

def zeroLeExp (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace NSFn5

theorem zero_lt_exp (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem zero_lt_zeroLe (u ϑ : ℝ) : 0 < zeroLeExp u ϑ := by
  unfold zeroLeExp
  split_ifs
  exacts [zero_lt_exp _, inv_pos.2 (zero_lt_exp _)]

theorem abs_log_exp_sub {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem abs_log_zeroLe_sub {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (zeroLeExp u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold zeroLeExp
  split_ifs with h
  · simpa using abs_log_exp_sub (mul_nonneg h hu)
  · have := abs_log_exp_sub (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : UltrafilterFilterLe}

theorem aux494 (σ : UltrafilterFilterLe) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendstoAtTop2.eventually_gt_atTop 0

theorem le_mul10 (σ : UltrafilterFilterLe) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoAtTop2.const_mul_atTop hε).eventually_ge_atTop C

def GtZeroFilterLeAdd (σ : UltrafilterFilterLe) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section GtZeroFilterLeAdd
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem GtZeroFilterLeAdd.aux164 {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    GtZeroFilterLeAdd σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J tendstoAtTop => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at tendstoAtTop

theorem GtZeroFilterLeAdd.trans (h₁ : GtZeroFilterLeAdd σ f g) (h₂ : GtZeroFilterLeAdd σ g h) : GtZeroFilterLeAdd σ f h :=
  .aux164 two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem GtZeroFilterLeAdd.div_le (H : GtZeroFilterLeAdd σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, aux494 σ] with J tendstoAtTop pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem GtZeroFilterLeAdd.aux142 (H : GtZeroFilterLeAdd σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.div_le hε)

theorem tendsto_eq_gt_div_eq_gt_div (h₁ : GtZeroFilterLeAdd σ f g) (h₂ : GtZeroFilterLeAdd σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (fn139 σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto5 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.div_le one_pos, h₂.div_le one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_eq_gt_div6 (h₁ : GtZeroFilterLeAdd σ f g) (h₂ : GtZeroFilterLeAdd σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_eq_gt_div_eq_gt_div h₁ h₂ hf hf
  rwa [le_antisymm (h₁.aux142 hf hg) (h₂.aux142 hg hf)]

theorem tendsto_eq_gt_mul_div (σ : UltrafilterFilterLe) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((aux494 σ).mono fun _ tendstoAtTop => (mul_div_cancel_right₀ _ tendstoAtTop.ne').symm)

theorem tendsto_eq_gt_log_zeroLe_div (σ : UltrafilterFilterLe) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (zeroLeExp (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendsto_eq_gt_div6 (fun ε hε => ?_) (fun ε hε => ?_) (tendsto_eq_gt_mul_div σ ϑ) <;>
  filter_upwards [aux494 σ, le_mul10 σ (Real.log 2) hε] with J pos tendstoAtTop <;>
  linarith [abs_le.1 (abs_log_zeroLe_sub pos.le ϑ)]
end GtZeroFilterLeAdd

def Mul2 (σ : UltrafilterFilterLe) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section Mul2
variable {m m' : ℕ → ℕ}

theorem mul_eq_gt (σ : UltrafilterFilterLe) (k : ℕ) : Mul2 σ fun _ => k :=
  ⟨1, le_mul10 σ _ one_pos⟩

theorem Mul2.add (h : Mul2 σ m) (h' : Mul2 σ m') : Mul2 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem Mul2.aux16 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, Mul2 σ (m i)) :
    Mul2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_eq_gt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem mul_mulLog_le_mul {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * mulLogMul m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * mulLogMul k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (zero_le_mulLog k)
    rw [mulLogMul]
    nlinarith
  · have : (m : ℝ) * mulLogMul m ≤ k * mulLogMul k :=
      mul_le_mul (by exact_mod_cast h) (monotone_mulLog h) (zero_le_mulLog m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem Mul2.gtZero_eq_gt_mul (h : Mul2 σ m) : GtZeroFilterLeAdd σ (fun J => m J * mulLogMul (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aux164 (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mul_mulLog_le_mul hε
  filter_upwards [h, aux494 σ, le_mul10 σ C hε] with J tendstoAtTop pos x2
  have := mul_le_mul_of_nonneg_left (tendstoAtTop.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem Mul2.mulLog_le_mul_mul_mul (h : Mul2 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), mulLogMul (m J) ≤ ε * σ.u J := by
  filter_upwards [h.gtZero_eq_gt_mul ε hε] with J tendstoAtTop
  refine le_trans ?_ (tendstoAtTop.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, mulLogMul]
  · exact le_mul_of_one_le_left (zero_le_mulLog _) (by exact_mod_cast pos)

theorem Mul2.le_exp2 (h : Mul2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.mulLog_le_mul_mul_mul hε, aux494 σ] with J tendstoAtTop pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) tendstoAtTop
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end Mul2

def GtZeroFilterAbsLe (σ : UltrafilterFilterLe) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def GtZeroFilter (σ : UltrafilterFilterLe) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (g J) (Real.exp ((a + ε) * σ.u J))

section GtZeroFilter
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem le_exp_mul (σ : UltrafilterFilterLe) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (le_mul10 σ C hε).mono fun J tendstoAtTop => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_add_div_mul (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf

theorem gtZero_zero_eq_gt2 (σ : UltrafilterFilterLe) (x : ℚ) : GtZeroFilterAbsLe σ 0 fun _ => x := fun ε hε => by
  simpa using le_exp_mul σ _ hε

theorem GtZeroFilterAbsLe.mul (h : GtZeroFilterAbsLe σ a c) (h' : GtZeroFilterAbsLe σ b c') : GtZeroFilterAbsLe σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_add_div_mul]
  gcongr

theorem gtZero3 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    GtZeroFilterAbsLe σ a c := fun ε hε => by
  filter_upwards [h, le_mul10 σ (Real.log 2) hε] with J h tendstoAtTop
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem gtZero_eq_gt_zeroLe (σ : UltrafilterFilterLe) (ϑ : ℝ) : GtZeroFilterAbsLe σ ϑ fun J => zeroLeExp (σ.u J) ϑ :=
  gtZero3 (fun _ => zero_lt_zeroLe _ _) <| (aux494 σ).mono fun J tendstoAtTop => by
    linarith [(abs_le.1 (abs_log_zeroLe_sub tendstoAtTop.le ϑ)).2]

theorem gtZero_sub_eq_gt (σ : UltrafilterFilterLe) (ϑ : ℝ) : GtZeroFilterAbsLe σ (-ϑ) fun J => (zeroLeExp (σ.u J) ϑ)⁻¹ :=
  gtZero3 (fun _ => inv_pos.2 (zero_lt_zeroLe _ _)) <| (aux494 σ).mono fun J tendstoAtTop => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (abs_log_zeroLe_sub tendstoAtTop.le ϑ)).1]

theorem GtZeroFilter.mono (h : GtZeroFilter σ a g) (le : a ≤ b) : GtZeroFilter σ b g := fun ε hε => by
  filter_upwards [h ε hε, aux494 σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem gtZero6 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (g J) (Real.exp (a * σ.u J))) : GtZeroFilter σ a g :=
  fun ε hε => by
    filter_upwards [h, aux494 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem gtZero_zero {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : GtZeroFilter σ 0 g := fun ε hε => by
  filter_upwards [le_exp_mul σ C hε] with J tendstoAtTop k i
  rw [zero_add]
  exact (h J k i).trans tendstoAtTop

theorem gtZero_eq_gt_zero : GtZeroFilter σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem gtZero_zero_eq_gt_selMat (f : ∀ J, κ J → ι J) : GtZeroFilter σ 0 fun J => selMat ℚ (f J) :=
  gtZero_zero (C := 1) fun J k i => by unfold selMat; split_ifs <;> simp

theorem gtZero_zero_eq_gt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : GtZeroFilter σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact gtZero_zero fun _ k i => hC ⟨(k, i), rfl⟩

theorem GtZeroFilter.gtZero_eq_gt_transpose (h : GtZeroFilter σ a g) : GtZeroFilter σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ tendstoAtTop k i => tendstoAtTop i k

theorem GtZeroFilter.smul (hc : GtZeroFilterAbsLe σ a c) (h : GtZeroFilter σ b g) : GtZeroFilter σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_add_div_mul]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem GtZeroFilter.add (h : GtZeroFilter σ a g) (h' : GtZeroFilter σ a g') : GtZeroFilter σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), le_exp_mul σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_add_div_mul a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem GtZeroFilter.mul [∀ J, Fintype (κ J)] (field125 : Mul2 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : GtZeroFilter σ a s) (h : GtZeroFilter σ b g) : GtZeroFilter σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', field125.le_exp2 (half_pos hε)] with J hs h hm k i
  have e := exp_add_div_mul (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_add_div_mul]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem GtZeroFilter.gtZero_eq_gt_fromCols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : GtZeroFilter σ a g) (h' : GtZeroFilter σ a g') :
    GtZeroFilter σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem GtZeroFilter.fn5 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, GtZeroFilter σ a (g i)) : GtZeroFilter σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ tendstoAtTop k p => tendstoAtTop p.1 k p.2
end GtZeroFilter

end NSFn5
end CoreLib

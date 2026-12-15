module

public import Arithmetic.CoreLib.ModP.SSupAbsExists

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux23

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section Sec40
theorem defOne_eq_gt_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : defOnePointEq (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * defOnePointEq a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := defOne_eq_gt_mul_expand_eq_mul (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem elimDiv_expand_pow_expand (f g : (ZMod p)[X]) (j : ℕ) :
    elimDivCoeff (expand _ (p ^ j) f) (expand _ (p ^ j) g) = elimDivCoeff f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, elimDiv_expand_eq_elimDiv, ih]

theorem isCoprime_eq_gt_pow (ha : ∀ v, Even (a v)) (h : IsCoprimeAndIsCoprime a N f g) (j : ℕ) :
    IsCoprimeAndIsCoprime (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := isCoprime_eq_gt_mul (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem sSup_eq_gt_pow (ha : ∀ v, Even (a v)) (j : ℕ) : sSupAbsExists (fun v => p ^ j * a v) N = p ^ j * sSupAbsExists a N := by
  obtain ⟨f, g, h, -⟩ := isCoprime_and_zero_le a ha N
  rw [sSup_eq_defOne (isCoprime_eq_gt_pow ha h j), defOne_eq_gt_pow, sSup_eq_defOne h]
end Sec40

section divZeroLt
theorem zero_lt_pow2 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem aux158 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := zero_lt_pow2 (p := p) e
  have hj := zero_lt_pow2 (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (zero_lt_pow2 (p := p) (e + j)), ← abs_div, abs_of_pos (zero_lt_pow2 (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (zero_lt_pow2 _).le
  exact_mod_cast h

theorem aux268 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(sSupAbsExists a' N : ℝ) / p ^ (e + j) - sSupAbsExists a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine aux158 ?_
  rw [← sSup_eq_gt_pow ha j]
  exact aux275 ha' fun v => (ha v).mul_left _

theorem aux202 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(defOnePointEq a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - defOnePointEq a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine aux158 ?_
  rw [← defOne_eq_gt_pow]
  exact aux331 _ _ N _ _
end divZeroLt

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem even2 (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem le61 (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (zero_lt_pow2 e), wt]
  push_cast at h ⊢
  linarith

theorem sub_div_pow_le (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (zero_lt_pow2 e), wt]
  push_cast at h ⊢
  linarith

theorem tendsto_eq_gt_div_pow_atTop_zero (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_eq_gt_div_pow_atTop (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (tendsto_eq_gt_div_pow_atTop_zero (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => sub_div_pow_le ω e v) fun e => le61 ω e v

omit [Fact p.Prime] in
theorem mul_add2 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem tendsto_eq_gt6 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_eq_gt_sum_mem_abs_add (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendsto_eq_gt_div_pow_atTop ω v).comp (tendsto_eq_gt6 e)

theorem tendsto_eq_gt_sum (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendsto_eq_gt_div_pow_atTop ω v).sub (tendsto_eq_gt_div_pow_atTop ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_eq_gt_sSup (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (sSupAbsExists (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (sSupAbsExists (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (tendsto_eq_gt_div_pow_atTop_zero _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (aux268 (even2 ω e) (even2 ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (zero_lt_pow2 e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [le61 ω e v, sub_div_pow_le ω e v, le61 ω (e + j) v, sub_div_pow_le ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (zero_lt_pow2 e).le
    obtain ⟨f, g, h, h0⟩ := isCoprime_and_zero_le _ (even2 ω e) N
    rw [sSup_eq_defOne h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem elimDiv_eq_elimDiv (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < defOnePointEq a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, IsCoprimeAndIsCoprime (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, elimDivCoeff (F m) (G m) = elimDivCoeff f g := by
  obtain ⟨j₀, x2⟩ := eventually_atTop.1 ((tendsto_eq_gt_sum_mem_abs_add ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := x2 j (by omega)
  have h2 := (abs_le.1 (aux202 (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (defOnePointEq (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← elimDiv_expand_pow_expand f g j]
  refine elimDiv_eq_elimDiv2 (even2 ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (zero_lt_pow2 _)).1 h3

theorem elimDiv_eq {δ : ℝ} (hδ : Tendsto (fun e => (sSupAbsExists (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsCoprimeAndIsCoprime (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, elimDivCoeff (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendsto_eq_gt_sum_mem_abs_add (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := isCoprime_and_zero_le _ (even2 ω e) N
  rw [sSup_eq_defOne h] at he
  exact ⟨elimDivCoeff f g, fun F G hFG => elimDiv_eq_elimDiv ω h.1 he hFG⟩

theorem zMod_isCoprime_of_exists (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsCoprimeAndIsCoprime (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => isCoprime_and_zero_le _ (even2 ω m) N
  exact ⟨F, G, h⟩
end Limit

end CoreLib.ModP.NSAux23

import Arithmetic.CoreLib.ModP.AlmostAll
import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2
import Arithmetic.CoreLib.ModP.PrOfEqGtPermute
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.ToInt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem _root_.Arithmetic2.NSDef.pow_le_eqEq_and (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, s.J ^ 20 ≤ s.eqEq16 n C₀ ∧
    ∀ p : PrimeWindow C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.eqEq16 n C₀ := by
  filter_upwards [Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n h,
    Arithmetic2.NSDef.le269 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hs tendstoAtTop
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) tendstoAtTop]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem le_and_mul_div_le_inv_pow {J a q : ℝ} (tendstoAtTop : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h9 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two tendstoAtTop 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem _root_.Arithmetic2.NSDef.zMod_one_pow_isUniform_of_abs_neZero (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (q : ℕ) [NeZero q] (X : Omega → ZMod q)
    (c : ℤ), s.eqEq16 n C₀ ≤ q → IsUniform X → ∀ p : PrimeWindow C₀ s.J, ∃ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniform E ∧
      prOf (fun ω => E ω ≠ zModDefOmega _ (fun ω => toInt X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic2.NSDef.pow_le_eqEq_and n h,
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num))] with s hs tendstoAtTop q _ X c hq hX p
  have hq' : (s.eqEq16 n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h6 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := le_and_mul_div_le_inv_pow tendstoAtTop (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, x2⟩ := NSAbsPrOf.aux180 (Nat.cast_le.1 hm) hX (NSAbsPrOf.indep_eq_gt2 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (cardDiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (NSAbsPrOf.prOf_eq_gt_not_le x2 fun ω e => by simp [zModDefOmega, toInt, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.Arithmetic2.NSDef.pred_toInt_of_abs_neZero (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (q : ℕ) [NeZero q] (X : Omega → ZMod q),
    s.eqEq16 n C₀ ≤ q → IsUniform X → Pred4 s n C₀ (toInt X) := by
  filter_upwards [Arithmetic2.NSDef.zMod_one_pow_isUniform_of_abs_neZero n h,
    Arithmetic2.NSDef.le269 0 (Arithmetic2.NSDef.le204 (by norm_num))] with s hs tendstoAtTop q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.Arithmetic2.NSDef.zMod_one_pow_isUniform_of_abs_omega : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {n C₀ : ℕ} {V : Omega → ℤ}, Pred4 s n C₀ V → ∀ p : PrimeWindow C₀ s.J,
    ∃ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniformEqGtAnd s E V := by
  filter_upwards [Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num))] with s tendstoAtTop n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.Arithmetic2.NSDef.lam_pow_mul_sqrt_of_abs_zero (c : ℕ)
    (h9 : 4 * c + 1 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lamInvPow c := by
  filter_upwards [Arithmetic2.NSDef.mul_lam_pow_le 3 (4 * c) (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 1 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hc tendstoAtTop hl τ N h0 hτ hN
  clear h9
  have h8 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ tendstoAtTop
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (NSAbsPrOf.binEntropy_le_mul_sqrt2 h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have h10 : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h8 (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.lamInvPow c := by rw [Sc.lamInvPow, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem pred_iff_loc_and_and {J z : ℝ} {L : Omega → ℤ} : Pred45 J z L ↔ Loc L ∧ ∀ A : Set ℤ, |prOf (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset CoordIdx}, DependsOn L (I : Set CoordIdx) → ∀ A : Set ℤ,
      prOf (fun ω => L ω ∈ A) = prOfImpFinSize I fun ω => L ω ∈ A := fun hI A => prOf_eq_prOf3 fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOn_set_coordIdx_iff.2 hI⟩, fun A => count (dependsOn_set_coordIdx_iff.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOn_set_coordIdx_iff.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem le99 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem prOf_eq_gt_toInt_mem_eq_mem {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : prOf (fun ω => toIntCoordOfMul z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := NSAbsPrOf.isUniform_coordOf3 (le99 hz) l
  refine (NSAbsPrOf.prOf_eq_gt_eq_one_zero hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((NSAbsPrOf.zMod_add_eq_mem _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc_toInt2 (z : ℝ) (l : ℕ) : Loc (toIntCoordOfMul z l) :=
  Loc.comp ⟨_, dependsOn_coordOf_coordIdx_finset_coordIdx_set _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem _root_.Arithmetic2.NSDef.pred_of_abs_omega (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (z : ℝ) (L : Omega → ℤ),
    s.logDefFilter n C₀ ≤ z → Pred45 s.J z L → Pred4 s n C₀ L := by
  filter_upwards [Arithmetic2.NSDef.zMod_one_pow_isUniform_of_abs_neZero n h,
    Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n h,
    Arithmetic2.NSDef.le254 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hs hD ht z L hz hL
  have h9 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.loc2, fun p => ?_⟩
  have hq : s.eqEq16 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.eqEq16 n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (NSAbsPrOf.isUniform_coordOf3 (le99 h9) 0) p
  obtain ⟨I, hI, hI'⟩ := NSAbsPrOf.and10 (loc_toInt2 z 0) hL.loc2
  obtain ⟨g, -, hg⟩ := renaming_one_and_prOf hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [prOf_eq_gt_toInt_mem_eq_mem h9]
    exact (abs_sub_le_iff.1 ((pred_iff_loc_and_and.1 hL).2 A)).2
  replace hτ := (prOf_permute_eq_prOf g (NSAbsPrOf.loc_eq_gt2 hE.1 (loc_toInt2 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨permute g E, hE.permute g, le_trans (NSAbsPrOf.prOf_le_prOf_add_prOf fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [zModDefOmega, ← not_not.1 h₂]
  exact h₁
theorem _root_.Arithmetic2.NSDef.of_abs_mul (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logDefFilter n C₀ ≤ z →
    coordIdxMulExp (z / 2 + s.logDefFilter n C₀) l ≠ coordIdxMulExp (z - Real.log (expDivTheorem z)) l' →
    let X := toIntCoordOfMul (z / 2 + s.logDefFilter n C₀) l
    let Y := toIntCoordOfMul (z - Real.log (expDivTheorem z)) l'
    let L := fun ω => X ω + expDivTheorem z * Y ω
    Pred45 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : Ren,
      prOf (fun ω => permute g (paired X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PrimeWindow C₀ s.J, ∃ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniform E ∧ Indep E L ∧
      prOf (fun ω => E ω ≠ zModDefOmega _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic2.NSDef.pow_le_eqEq_and n h,
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.aux494] with s hs tendstoAtTop hpos z l l' hz ne X Y L
  set D : ℝ := (s.eqEq16 n C₀ : ℝ)
  have h6 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h9 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (tendstoAtTop.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have field25 : Real.exp (s.logDefFilter n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logDefFilter n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← field25, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expDivTheorem z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have h10 : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := NSAbsPrOf.one_le_and_one hD hx (A := ⌊Real.exp (z / 2 + s.logDefFilter n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expDivTheorem z))⌋₊) (Q := expDivTheorem z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, field25]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), h10]) (by rw [h10]) rfl
  have : NeZero (expDivTheorem z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logDefFilter n C₀)⌋₊ + 1) / expDivTheorem z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := isUniform_paired_iff_isUniform.2 ⟨NSAbsPrOf.isUniform_coordOf3 (l := l) (by omega), NSAbsPrOf.isUniform_coordOf3 (l := l') (by omega),
    NSAbsPrOf.indep_coordOf ne⟩
  have small := (le_and_mul_div_le_inv_pow tendstoAtTop zero_le_one (h6 1 (by linarith)) hD0).2
  have h11 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨pred_iff_loc_and_and.2 ⟨NSAbsPrOf.loc_eq_gt2 (loc_toInt2 _ l) (loc_toInt2 _ l') fun a b => a + expDivTheorem z * b, fun A =>
    (NSAbsPrOf.abs_prOf_eq_gt rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v fn94 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := NSAbsPrOf.prOf_eq_gt_permute hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (le_and_mul_div_le_inv_pow tendstoAtTop (abs_nonneg (v : ℝ)) (h6 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two tendstoAtTop 5)
    obtain ⟨hm₁, hm₂⟩ := le_and_mul_div_le_inv_pow tendstoAtTop (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := NSAbsPrOf.zMod_isUniform_and_indep rfl (Nat.cast_le.1 hm₁) hXY
    have h8 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end CoreLib.ModP

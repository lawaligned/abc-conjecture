module

public import Arithmetic.CoreLib.ModP.AddZeroGenFrobIterEqSubBoxProd
public import Arithmetic.CoreLib.ModP.InterIccFinite

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : RFiltration.Opposite α α') {ϱ : ℕ}

def sumMemEqGt (ϱ f : ℕ) (x : Pred36 (Struct34.frobIter K p) M) (i : ℕ) : ℝ :=
  sumMemTheorem (fun n => (mulPowDefOppositePairSub p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (Pred36.eq47 (f + i) (0 : K) (mulPowDefOppositePairSub p h (f + i) 0 ϱ) x)

theorem spread_add_zero_mulPow {I : Type} [Fintype I] {e c : ProjLine.OppositePair M} {Γ Γ₀ Γ₁ : Set ℝ} (C : Struct7 e α α' ϱ Γ I)
    (h₁ : RFiltration.Pred64 e.z e.z' α) (h₂ : RFiltration.Pred64 e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : AndStepEq e c fun m => mulPowDefOppositePairSub p h (f + i) (τ m) ϱ) {X : SatIsSaturatedNamespace M}
    (hX : X.BddAboveRangeEq) (hXe : ∀ u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ S, RFiltration.Pred37 e.z e.z' S → S.mapEnd u ≤ S) →
      ∀ q, (X.b q).mapEnd u ≤ X.b q)
    (g₀ : fn167 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, fn167 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : fn167 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.fn45 Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.fn45 Γ₁ δ₁)) ≤ β) :
    ModularVal.spread (Pred36.eq47 (f + i') (0 : K) (mulPowDefOppositePairSub p h (f + i') 0 ϱ) (Pred36.gen (Struct34.frobIter K p) f X hX))
      ((mulPowDefOppositePairSub p h (f + i') 0 ϱ).eq50 Unit (Pred36.eq47 (f + i) (0 : K) c (Pred36.gen (Struct34.frobIter K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (sumMemEqGt h ϱ f (Pred36.gen (Struct34.frobIter K p) f X hX) i' - sumMemEqGt h ϱ f (Pred36.gen (Struct34.frobIter K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have defEqPowerOf := (pow_zero_subset_pow p f i₀).trans g₀
  have hx := C.abs_pow_mul_abs (p := p) f
  have andLevelCompInl := C.struct_mulPow_add_zero h h₁ h₂ f i₀ (g₀.trans s₀)
  have h6 := C.struct_mulPow_add_zero h h₁ h₂ f i' g'
  have h8 := C.struct_mulPow_eq_gt h h₁ h₂ f zero (defEqPowerOf.trans s₀)
  have rep := C.struct_eq_gt3 hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.struct_mulPow_eq_gt h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, x2⟩ := C.struct41 fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + fn67 (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have imp2 : ModularVal.spread (Pred36.eq47 (f + i) (0 : K) d (Pred36.gen (Struct34.frobIter K p) f X hX))
      (Pred36.eq47 (f + i) (0 : K) c (Pred36.gen (Struct34.frobIter K p) f X hX)) ≤ 4 * val (C.E (C.fn45 Γ₀ δ₀)) := by
    rw [add_zero_gen_frobIter, add_zero_gen_frobIter]
    refine C.spread_le_mul_dimOf x2 rep (fun k hk => ?_) _ (by rw [ptMatrix_det_eq_one]; exact one_ne_zero)
    rw [← C.mul_add_eq_mul_add_mul hN (pos i) (hτ _) defEqPowerOf hδ₀ hk]
    congr 1
    push_cast; ring
  have aux25 : C.Pred51 C.m (C.boxProdFinMul (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.fn125 (ptMatrix (0 : K)) _)) :=
    ImpIdemMul.pred_boxProd fun m => pred_one5 X (by rw [C.mul_eq_inter, Set.inter_self])
      (fun q => pred_one_iff_mapEnd.2 (hXe _ (C.pred5 m) q)) _ _
  have core := C.spread_sub_le_mul (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) aux25
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + fn67 (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.mul_le_mul_of_not_mem_eq hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.mul_le_mul_of_not_mem_eq hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (mulPowDefOppositePairSub p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(h8 n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← ImpIdemMul.add_zero_gen_frobIter_eq_sub_boxProd p hx f i₀ hX (fun k => zero_le_and_lt (pos _) le_rfl _) andLevelCompInl,
    ← ImpIdemMul.add_zero_gen_frobIter_eq_sub_boxProd p hx f i' hX (fun k => zero_le_and_lt (pos _) le_rfl _) h6,
    ← ImpIdemMul.add_zero_gen_frobIter_eq_sub_boxProd p hx f i hX (fun k => zero_le_and_lt (pos _) (hτ _).1 _) x2, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [h6.eq50, sumMemEqGt, sumMemEqGt]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (ModularVal.le_add18 _ _ _).trans ((add_le_add core ((C.spread_le_spread6 _ _ _).trans imp2)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem spread_zero_mulPow_zero (ϱ f : ℕ) {X : SatIsSaturatedNamespace M} (hX : X.BddAboveRangeEq) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : ProjLine.OppositePair M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ S, RFiltration.Pred37 e.z e.z' S → S.mapEnd u ≤ S) → ∀ q, (X.b q).mapEnd u ≤ X.b q) →
      RFiltration.Pred64 e.z e.z' α → RFiltration.Pred64 e.z e.z' α' → AndStepEq e c (fun m => mulPowDefOppositePairSub p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        ModularVal.spread (Pred36.eq47 j' (0 : K) (mulPowDefOppositePairSub p h j' 0 ϱ) (Pred36.gen (Struct34.frobIter K p) f X hX))
          ((mulPowDefOppositePairSub p h j' 0 ϱ).eq50 Unit (Pred36.eq47 j (0 : K) c (Pred36.gen (Struct34.frobIter K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (sumMemEqGt h ϱ f (Pred36.gen (Struct34.frobIter K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => sumMem_le_card_mul _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, sumMemEqGt h ϱ f (Pred36.gen (Struct34.frobIter K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := aux467 α α' ϱ (inter_icc_finite (zero_lt_pow2 p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := div_pow_le p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, fn167 (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => inter_icc_finite (zero_lt_pow2 p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := aux467 α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := div_pow_le p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := aux178 p h ϱ e h₁ h₂ (Γ := fn167 (p ^ (f + i')) 0 ∪ (fn167 (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, fn167 (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (inter_icc_finite (zero_lt_pow2 p _) _ _ _).union ((inter_icc_finite (zero_lt_pow2 p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := fn167 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := fn167 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, fn167 (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := fn167 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := fn167 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, fn167 (p ^ (f + i)) (τ m)))
  refine (spread_add_zero_mulPow h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => fn167 (p ^ (f + i)) (τ m)) (abs_le.1 (C.absLe k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end CoreLib.ModP.NSImpIdemMul

module

public import Arithmetic.CoreLib.Liouville.NeTheoremPos
public import Arithmetic.CoreLib.Liouville.BoxProdEqGtFinImp

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → Plane} {e : NS3 → Λ}

open Classical in
noncomputable def absOneNeAnd (e : NS3 → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ NeTheoremPos e z.1 z.2}

theorem mem_absOne_iff_ne {p q : Λ} : (p, q) ∈ absOneNeAnd e ↔ p ≠ q ∧ NeTheoremPos e p q := by simp [absOneNeAnd]

theorem absOne_nonempty (he : ∀ l, pos (e l) = zeroSubAdd l) : (absOneNeAnd e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_absOne_iff_ne.2 ⟨fun h => ?_, neTheorem_zero_one he _ _⟩⟩
  simpa using injective_zeroSub ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem zeroLt_memEq_push_tensorProd (he : ∀ l, pos (e l) = zeroSubAdd l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (h6 : ∀ f : ImpZeroImp Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ absOneNeAnd e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (defSumLogStruct (ℓ i) id) + ρ i * s ≤ f.val (defSumLogStruct b id))
    (h : ∀ f : ImpZeroImp Λ, f.StructMemEqDef → (∀ p q, NeTheoremPos e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (defSumLogStruct (ℓ i) id) + ρ i ≤ f.val (defSumLogStruct b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (defSumLogStruct x id) + f.val (defSumLogStruct b id)) :
    ZeroLtImpExistsMem MemSetImp.memEqUniv (push e (fn91 Q)) (tensorProd x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine ZeroLtImpExistsMem.aux197 (hx.1.tensorProd hb.1) (tensorProd_ne_zero hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (defSum_le_sum_true f e Q).trans ?_
  obtain ⟨s, hs, hd, x2⟩ := h6 f
  have hd' : ∀ p q, NeTheoremPos e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.eq_zero44, dist_self, mul_zero]
    · exact hd (p, q) (mem_absOne_iff_ne.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_true_false_le he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.zero_le29 (defSumLogStruct x id), f.zero_le29 (defSumLogStruct b id)]
  have h1 := h (f.rescaleBy s⁻¹ (inv_nonneg.2 hs.le)) (ImpZeroImp.Struct19.rescaleBy hf _ _)
    (fun p q hpq => by rw [ImpZeroImp.rescaleBy_eq_mul5, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [ImpZeroImp.rescaleBy_eq_mul, ImpZeroImp.rescaleBy_eq_mul, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (x2 i hi)
      field_simp
  simp only [ImpZeroImp.rescaleBy_eq_mul, ImpZeroImp.rescaleBy_eq_mul5, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem le_and_le_log_and_log_le {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem le_and_le {ι : Type} [Fintype ι] (l : ι → Struct33 Plane) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).sumLogCard) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).sumLogCard := fun i => (l i).existsFinset_sumLog.zero_le29
  have hS : 0 ≤ ∑ i, (l i).sumLogCard := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).sumLogCard + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).sumLogCard + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).sumLogCard + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem fintype_imp_le_and (F : Flat) (hF : F.StructMemEqDef) (hF' : F.Pred35) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → Struct33 Plane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → Plane) (e : NS3 → Λ) (π : Plane → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = zeroSubAdd l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : Struct33 Plane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.sumLogCard ≤ N →
        (∀ G : Flat, G.StructMemEqDef → G.Pred35 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          ZeroLtImpExistsMem MemSetImp.memEqUniv (push e (fn91 (Fin w))) (tensorProd (powerOf ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (defSumLogStruct b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', x2, x3⟩ := le_and_le l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := sum_true_false_le_of_exists_gt F l hl hκ' x3
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := dist_pos_le_and hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => and_integral_smul (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : ImpZeroImp Λ) i, f.val (defSumLogStruct (ℓ i) id) = f.val (defSumLogStruct (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have h8 : ℓ i₀ ≠ 0 := push_ne_zero (smul_ne_zero (hq' i₀) h₀) _
  have h9 : ∀ f : ImpZeroImp Λ, f.val (defSumLogStruct (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.impFintypeDecidableEqFintypeImp _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, x4⟩ := mul_defSum_add_sub (A := fun i _ => ∀ v, (l i).X v) (E := absOneNeAnd e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.pullback pos) (absOne_nonempty he)
    (fun z hz => dist_pos.2 (hpos.ne (mem_absOne_iff_ne.1 hz).1)) (fun z _ => by rw [ImpZeroImp.pullback_eq, F.eqDist])
    (fun i => (hint i).push _) h8
  obtain ⟨ϱ, h10⟩ := exists_nat_gt (2 * c / κ)
  have h11 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) h10
  rw [div_lt_iff₀ hκ] at h10
  set M := ∑ i, (F.pullback pos).val (defSumLogStruct (ℓ i) id)
  have hM : ∀ i, (F.pullback pos).val (defSumLogStruct (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.pullback pos).val (defSumLogStruct (ℓ i) id)) (fun i _ => ImpZeroImp.zero_le29 _ _) (mem_univ i)
  have h14 : 0 ≤ M := (ImpZeroImp.zero_le29 _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have h15 : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 h11, by linarith,
    fun x N v hx hx0 hy hN h16 fn94 => ?_⟩
  have h17 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := le_and_le_log_and_log_le (mul_pos h15 h17)
  have h18 : 0 ≤ 2 * κ' * N := by positivity
  have h19 : v ≤ N := by
    have := F.le_mul13 (x.existsFinset_sumLog.mono h16) 0 zero_le_one fun u => by simpa [F.eqDist] using hy u
    linarith [fn94 F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, x5, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le h17.le (by linarith), fun _ => max_le⟩
  have h20 : ϱ * u ≤ ϱ * N := by gcongr
  have h22 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have h24 : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le h14]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.pullback pos).val (defSumLogStruct (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (ImpZeroImp.zero_le29 _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, x6, hY, hbz, x7, h6⟩ := x4 a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine zeroLt_memEq_push_tensorProd he _ ⟨(hx.push _).powerOf _, powerOf_ne_zero (push_ne_zero hx0 _) _⟩ ⟨hb, x6⟩ ℓ a _ h6
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (defSumLogStruct x.T (π ∘ x.y)) := f.zero_le29 _
    have h25 : 0 ≤ ϱ * f.val (defSumLogStruct x.T (π ∘ x.y)) := by positivity
    have x8 := Real.log_natCast_nonneg w
    have x9 := mul_le_mul_of_nonneg_right (sum_true_false_le (s := 1) he f zero_le_one (by simpa using hd)) x8
    have hgauge := hfb i₀ h8
    rw [h9, h9] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy h16 fn94 f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h x8]
    ·
      have h' : (F.pullback pos).val (defSumLogStruct (ℓ i) id) + δ / 4 ≤ f.val (defSumLogStruct (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, ImpZeroImp.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) h11.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv h11.le
    have h3 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (defSumLogStruct b pos) ≤ 32 * Real.log w - ϱ * u + c := x7
    linarith

end Liouville

end CoreLib

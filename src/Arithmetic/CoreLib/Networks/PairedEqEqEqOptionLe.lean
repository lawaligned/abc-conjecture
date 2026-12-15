module

public import Arithmetic.CoreLib.Networks.NormZeroPlaneNorm
public import Arithmetic.CoreLib.Networks.EqOptionEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq4

variable {I : Finset BitIdx} {x : VarPath BitIdx} {j : ℕ}

theorem zero_le_logImage (Y : VarT BitIdx) : 0 ≤ logImageCMFieldProperties Y I j := Real.log_natCast_nonneg _

theorem logImage_le_pow_mul (Y : VarT BitIdx) : logImageCMFieldProperties Y I j ≤ 2 ^ j * Real.log (Fintype.card (ImpFinSize I)) := by
  classical
  have h : #(univ.image (CMFieldProperties.fn225 Y : CMFieldProperties I j → Struct36 I j)) ≤ Fintype.card (ImpFinSize I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (ImpFinSize I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (ImpFinSize I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logImageCMFieldProperties]
  rcases Nat.eq_zero_or_pos #(univ.image (CMFieldProperties.fn225 Y : CMFieldProperties I j → Struct36 I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem sum_mul_castSucc_sub {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def fn74 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : LabelledNetwork (Fin (N i)) :=
  eqEq21 (Fin (N i)) (fun α => if α ≤ i then e α * logRatio j else 0)
    (-(e i * logRatio j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem log_le_pow_mul (hx : field45 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : CMFieldProperties I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (ImpFinSize I))) ∧
      (eqOptionExistsMemAbbrev I j x).Eq16 ((LabelledNetwork.piProd (fn74 e N j)).pullback f) ∧ (LabelledNetwork.eqEq8 _).Eq16 ((LabelledNetwork.piProd (fn74 0 N j)).pullback f) := by
  obtain ⟨n, e, he, h0, hE⟩ := zero_zero fun e (he : e ∈ existsMemZeroFilter x) => zero_lt22 he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → VarT BitIdx := Fin.snoc (fun α => x (e α)) ⊤
  have h6 : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have h8 : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have h9 : Y 0 = ⊥ := (h6 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact h8 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [h6, h6]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := eq339 hj Y hY (h9 ▸ bot_le) h8
  have det : ∀ e', OneEqOneZeroNe ((LabelledNetwork.piProd (fn74 e' N j)).pullback f) fun ω l => f ω l.1 := fun e' =>
    (OneEqOneZeroNe.piProd fun i => oneEq_eqEq_eq_gt _ _ _).pullback f
  have word : ∀ {e' ω ω'}, (∀ l, ((LabelledNetwork.piProd (fn74 e' N j)).pullback f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : existsMemZeroFilter x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : existsMemZeroFilter x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((LabelledNetwork.piProd (fn74 e N j)).pullback f).d ⟨i, some α⟩ = (eqOptionExistsMemAbbrev I j x).d (some u) := fun u α i hα hi => by
    simp only [LabelledNetwork.pullback, LabelledNetwork.piProd, fn74, eqEq21, eqOptionExistsMemAbbrev, eqOptionEqRecCMFieldProperties, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, aux430 (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    aux430 (OneEqOneZeroNe.eqEq8 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, logImage_le_pow_mul (I := I) (j := j) (Y i.castSucc), zero_le_logImage (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.fn225 (x u) = ω'.fn225 (x u)
      rw [← hα, ← h6]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -logRatioDivMul x I j = ∑ i, -(e i * logRatio j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [logRatio_eq_logRatio_div hx.1.1 e he h0 (hE.symm ▸ memZero_existsMem hx.1.1)]
    simp only [← h6, Fintype.card_fin, hN]
    rw [← sum_mul_castSucc_sub e h0 (fun i => logImageCMFieldProperties (Y i) I j) (by rw [h8, logImage_top_eq_zero]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [LabelledNetwork.eqEq8, LabelledNetwork.pullback, LabelledNetwork.piProd, fn74, eqEq21]

private theorem le_mul_logRatio_zero {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * logRatio j else 0) ∈ Set.Icc 0 (e i * logRatio j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (zero_lt_logRatio j).le, mul_le_mul_of_nonneg_right (he h) (zero_lt_logRatio j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (zero_lt_logRatio j).le⟩

private theorem paired_piProd_le_prod (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (h6 : Monotone e') (h8 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (paired s (LabelledNetwork.piProd (fn74 e N j)) (LabelledNetwork.piProd (fn74 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (paired_piProd_le_prod_paired F hs.le hG (fun i => oneEq_eqEq_eq_gt _ _ _) fun i => oneEq_eqEq_eq_gt _ _ _).trans
    (prod_le_prod₀ (fun i _ => Network.zero_le14 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (paired_eqEq_sub_div F (mul_nonneg (h0 i) (zero_lt_logRatio j).le) (mul_nonneg (h8 i) (zero_lt_logRatio j).le)
    (le_mul_logRatio_zero he h0 j i) (le_mul_logRatio_zero h6 h8 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, logRatio_pow_eq_div_pow]
  field_simp
  ring

private theorem paired_eqEq_eqOption_le (F : Flat) (hx : field45 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (paired s (LabelledNetwork.eqEq8 _) (eqOptionExistsMemAbbrev I j x)).ex F G ≤ B ∧ (paired s (eqOptionExistsMemAbbrev I j x) (LabelledNetwork.eqEq8 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := log_le_pow_mul hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (ImpFinSize I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (CMFieldProperties.nonempty6 hj).map f
  constructor
  · refine (Network.Eq16.le257 F (paired2 h₂ h₁) hG).trans ?_
    rw [paired_pullback_eq_paired]
    simpa using paired_piProd_le_prod F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (Network.Eq16.le257 F (paired2 h₁ h₂) hG).trans ?_
    rw [paired_pullback_eq_paired]
    simpa using paired_piProd_le_prod F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem paired_eqOption_le (F : Flat) {x y : VarPath BitIdx} (hx : field45 I x) (hy : field45 I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (paired s (eqOptionExistsMemAbbrev I j y) (eqOptionExistsMemAbbrev I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := paired_eqEq_eqOption_le F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := paired_eqEq_eqOption_le F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := Network.Eq16.le257 F (paired_add_paired_eqEq_mul_paired_eqEq (s / 2) (s / 2) (eqOptionExistsMemAbbrev I j y) (eqOptionExistsMemAbbrev I j x)) hs
  rw [add_halves, Network.mul_eq_mul7, shift_eq] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (Network.zero_le14 _ _ _) ((Network.zero_le14 _ _ _).trans (hB j hj).1))

end CoreLib.Networks.NSEq4

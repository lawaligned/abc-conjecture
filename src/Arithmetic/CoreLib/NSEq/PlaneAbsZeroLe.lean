module

public import Arithmetic.CoreLib.NSEq.DistPowEqZero
public import Arithmetic.CoreLib.NSEq.ProjIccZeroOne

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace NSEq17
variable {P : Type} {G : ImpZero P}

theorem tendsto_eq_gt_mul_add_div_sub {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem geodPt_eq_geodPt_add (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodPt (G.geodPt a b r) b τ) = G.d q (G.geodPt a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (eq294 _ (geodPt_eq_zero G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [geodPt_eq_abs_sub_abs_mul G a b hr hm, geodPt_eq_one_sub G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [geodPt_eq_one_sub G a b hm, geodPt_eq_one_sub G a b hr]; ring

theorem geodPt_eq_geodPt_sub (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodPt (G.geodPt a b r) a τ) = G.d q (G.geodPt a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (eq294 _ (geodPt_eq_zero G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [geodPt_eq_abs_sub_abs_mul G a b hr hm, G.eq137 _ a, geodPt_eq_mul G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.eq137 _ a, G.eq137 _ a, geodPt_eq_mul G a b hm, geodPt_eq_mul G a b hr]; ring

noncomputable def fn215 {Q : Type} (fn201 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then fn201 b (t / β) else fn201 a (-t / α)

namespace ZeroZero
variable {Q : Type} {G₁ : ImpZeroImp Q} {fn201 : P → ℝ → Q}

theorem eq564 {z a b : P} (h : ZeroZero G z G₁ fn201) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (fn215 fn201 a b (G.d z a) (G.d z b) s) (fn215 fn201 a b (G.d z a) (G.d z b) t) = |s - t| := by
  have opposite2 : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (fn201 a (-t / G.d z a)) (fn201 b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.eq_mul_add_mul hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold fn215
  split_ifs with hs ht ht
  · rw [h.eq_abs_sub_abs b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.eq137, opposite2 s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [opposite2 t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.eq_abs_sub_abs a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem mul_one_sub_mul_pow_le_pow {a b q : P} {r κ : ℝ} (h : ZeroZero G (G.geodPt a b r) G₁ fn201) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.geodPt a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (fn201 q s) (fn215 fn201 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.geodPt a b r)) * κ * t + (s * G.d q (G.geodPt a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold fn215
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.pow_le_mul_pow_add_mul_add b q hs hτ ((tendsto_eq_gt_mul_add_div_sub        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [ne_zero_and_div hτ] with n         ⟨hn, hn'⟩
      rw [geodPt_eq_geodPt_add a b q hr' hn', G.eq137       _ q]
      congr 4
      field_simp
    · rw [geodPt_eq_one_sub G a b hr', G.eq137 _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.pow_le_mul_pow_add_mul_add a q hs hτ ((tendsto_eq_gt_mul_add_div_sub hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [ne_zero_and_div hτ] with n ⟨hn, hn'⟩
      rw [geodPt_eq_geodPt_sub a b q hr' hn', G.eq137 _ q]
      congr 4
      field_simp
      ring
    · rw [G.eq137 _ a, geodPt_eq_mul G a b hr', G.eq137 _ q]
      field_simp
      ring

theorem mul_one_sub_mul_smul_geodPt_smul {a b q : P} {r θ : ℝ} (h : ZeroZero G (G.geodPt a b r) G₁ fn201) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.geodPt a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (fn215 fn201 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (fn215 fn201 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    Eq18 G₁ (fn215 fn201 a b (r * G.d a b) ((1 - r) * G.d a b)) (fn201 q s)
      (s • G.d q (G.geodPt a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.geodPt a b r) • !₂[Real.cos θ, Real.sin θ] : Plane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.geodPt a b r)) * Real.cos θ * t + (s * G.d q (G.geodPt a b r)) ^ 2 := fun t => by
    simp only [dist_pow_eq_zero, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.geodPt a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine aux176 G₁ hγ (fun t => (h.mul_one_sub_mul_pow_le_pow hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.zero_le22 ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, fn215, ite_eq_left le_rfl, zero_div, G₁.eq137, h.zero_eq_mul b q hs, G.eq137 _ q]
  ring

end ZeroZero

theorem mem_plane_abs_zero {Q₁ : Type} {G₁ : ImpZero Q₁} {fn201 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : ZeroZero G (G.geodPt a b r) G₁.toImpZeroImp fn201) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.geodPt a b s)) (-Real.cos θ * G.d a b) r) {A B Q : Plane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.geodPt a b r) • !₂[Real.cos θ, Real.sin θ]) (h6 : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : Plane → Q₁, (∀ p ∈ {w : Plane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : Plane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (fn201 (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h8 : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.geodPt a b r) a = r * G.d a b := by rw [G.eq137, geodPt_eq_mul G a b hr']
  have hb := geodPt_eq_one_sub G a b hr'
  have hγ := h.eq564 (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have h9 := h.mul_one_sub_mul_smul_geodPt_smul hr hd hab hγ h8.le
  rw [← hQ] at h9
  obtain ⟨f, hf, x2⟩ := one_sub_smul_zero G₁ hγ (Q := T • Q) (mul_pos h8 h6) h9
  have h10 : ∀ s, G₁.d (f !₂[s, 0]) (fn215 fn201 a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := x2 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, geodPt_zero_eq2]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := h10 (-(r * G.d a b))
    rwa [fn215, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := h10 ((1 - r) * G.d a b)
    rwa [fn215, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := x2 0 T⁻¹ hl
    have h11 : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : Plane) = Q := by
      ext i; fin_cases i <;> simp [h8.ne']
    rw [h11, fn215, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (fn201 q 1) = 0
    rw [hf, G₁.eq137]
    refine geodPt_eq_zero G₁ ⟨inv_nonneg.2 h8.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.zero_eq_mul b q zero_le_one, h.zero_eq_mul b q h8.le]
      field_simp
    · rw [h.eq_abs_sub_abs q zero_le_one h8.le, h.zero_eq_mul b q h8.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem convex_plane_abs_zero (h : ℝ) : Convex ℝ {w : Plane | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : Plane => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem plane_abs_zero_le {h : ℝ} {c : Plane} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : Plane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : Plane => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem eq_gt_sum_smul_of_exists_flat (G : ImpZero P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.geodPt a b r))
    (hd : HasDerivAt (fun s => G.d q (G.geodPt a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : Plane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.geodPt a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.Pred35 ∧ (∀ O, G.Struct19 O → F'.Struct19 O) ∧
      ∀ (x : Struct33 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.ExistsFinsetNe N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, fn201, x2, x3, hcone⟩ := struct_imp_struct_and_struct_eq_gt G (G.geodPt a b r)
  have h6 : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc h6)
  have h8 : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, h9⟩ := mem_plane_abs_zero hcone hr hab hd hA hB hQ h6 hT
  rw [h8] at hf
  have hH := convex_plane_abs_zero (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : Plane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos h6 hc
    · simpa [hB] using add_pos h6 hc
    · simpa [h6.le] using hc
  obtain ⟨F', hhom, x4, hle⟩ := G₁.le_eq_gt_add f _ hH c (plane_abs_zero_le hc (lt_add_of_pos_left _ h6)) hf
  refine ⟨F', hhom, fun O hO => x4 O (x2 O hO), fun x N ε l hN hε hl h10 => ?_⟩
  have h11 : ∀ v, G₁.d (fn201 (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine le92 _ hε ((sum_pow_sum_mul_pow _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (h10 v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [eq294 _ (h9 i)]
    exact pow_le_pow_left₀ (G₁.zero_le22 ..) (hcone.one_le10 _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.eq_le_add_mul (x := { x with y := fun v => fn201 (x.y v) 1 }) hN _ hε h11
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (x3 x) _))

end NSEq17

end CoreLib

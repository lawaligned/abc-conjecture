module

public import Arithmetic.CoreLib.NSEq.GeodPtEqMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace NSEq17
variable {P : Type} (G : ImpZero P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def projIccZeroOne (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem projIcc_mem_icc_zero (r : ℝ) : projIccZeroOne r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem projIcc_eq {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : projIccZeroOne r = r := by
  rw [projIccZeroOne, Set.projIcc_of_mem _ hr]

theorem projIcc_le_abs (r : ℝ) : projIccZeroOne r ≤ |r| := by
  rw [projIccZeroOne, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem mul_geodPt_one_projIcc (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.geodPt (p.1 n) (q.1 n) (projIccZeroOne r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := projIcc_mem_icc_zero r
  refine ⟨(1 - projIccZeroOne r) * b + projIccZeroOne r * b', fun n => ?_⟩
  have h := le_one_sub_mul _ hr (geodPt_eq_mul G (p.1 n) (q.1 n) hr) (geodPt_eq_one_sub G _ _ hr) z
  rw [G.eq137 _ z, G.eq137 _ z, G.eq137 _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def eqGtGeodPt (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.geodPt (p.1 n) (q.1 n) (projIccZeroOne r), mul_geodPt_one_projIcc G z p q r⟩

theorem mul_geodPt_projIcc_div (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.geodPt z p (projIccZeroOne (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [geodPt_eq_mul G z p (projIcc_mem_icc_zero _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.zero_le22 ..)
  refine (mul_le_mul_of_nonneg_left (projIcc_le_abs _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def fn201 (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.geodPt z p (projIccZeroOne (t / n)), mul_geodPt_projIcc_div G z p t⟩

def eq9 (n : ℕ) : ImpZeroImp (Germ G z) := (G.pullback fun p : Germ G z => p.1 n).rescaleBy n (Nat.cast_nonneg n)

theorem eq_mul_one3 (n : ℕ) (p q : Germ G z) : (eq9 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [eq9, ImpZeroImp.rescaleBy_eq_mul5, ImpZeroImp.pullback_eq]

theorem ne_zero_and_div {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def ZeroZero {Q : Type} (G₁ : ImpZeroImp Q) (fn201 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.geodPt z p (s / n)) (G.geodPt z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (fn201 p s) (fn201 p' t)))

theorem struct_imp_struct_and_struct_eq_gt : ∃ (Q : Type) (G₁ : ImpZero Q) (fn201 : P → ℝ → Q), (∀ O, G.Struct19 O → G₁.Struct19 O) ∧
    (∀ x : Struct33 P, G₁.val { x with y := fun v => fn201 (x.y v) 1 } ≤ G.val x) ∧ ZeroZero G z G₁.toImpZeroImp fn201 := by
  obtain ⟨F, hF, h6⟩ := ImpZeroImp.aux232 (hyperfilter ℕ) (eq9 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.le_add4 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.eq137 (p.1 n) z] at t
    rw [eq_mul_one3]
    linarith [hb n, hb' n]
  have hd := ImpZeroImp.tendsto_eq_gt7 hF
  have h8 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (eqGtGeodPt G z p q r) = r * F.d p q ∧
      F.d (eqGtGeodPt G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [eq_mul_one3, eqGtGeodPt, projIcc_eq hr, geodPt_eq_mul G _ _ hr]; ring
    · simp only [eq_mul_one3, eqGtGeodPt, projIcc_eq hr, geodPt_eq_one_sub G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, eqGtGeodPt G z, h8⟩, fn201 G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact h6 O (Eventually.of_forall fun n => ImpZeroImp.Struct19.rescaleBy (ImpZeroImp.Struct19.pullback hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [ne_zero_and_div zero_le_one] with n ⟨hn, hr⟩
    have h := G.aux104 x.T (fun _ => z) x.y (fun v => G.geodPt z (x.y v) (1 / n)) hr fun v => G.memIccZero _ _ _ hr
    rw [G.impFintypeDecidableEqFintypeImp x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (defSumLogStruct x.T fun v => G.geodPt z (x.y v) (projIccZeroOne (1 / n))) = _
    rw [projIcc_eq hr]
  · refine (hd (fn201 G z p s) (fn201 G z p' t)).congr' ?_
    filter_upwards [ne_zero_and_div hs, ne_zero_and_div ht] with n hs' ht'
    simp only [eq_mul_one3, fn201, projIcc_eq hs'.2, projIcc_eq ht'.2]

namespace ZeroZero
variable {G z} {Q : Type} {G₁ : ImpZeroImp Q} {fn201 : P → ℝ → Q} (h : ZeroZero G z G₁ fn201)
include h

theorem eq_abs_sub_abs (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (fn201 p s) (fn201 p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ne_zero_and_div hs, ne_zero_and_div ht] with n hs' ht'
  rw [geodPt_eq_abs_sub_abs_mul G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem zero_eq_mul (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (fn201 p 0) (fn201 p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ne_zero_and_div ht] with n ht'
  rw [zero_div, eq285 _ (geodPt_zero_eq2 G z p), geodPt_eq_mul G z p' ht'.2]
  field_simp [ht'.1]

theorem one_le10 (p p' : P) : G₁.d (fn201 p 1) (fn201 p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [ne_zero_and_div zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (geodPt_le_mul G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem eq_mul_add_mul {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (fn201 a s) (fn201 b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ne_zero_and_div hs, ne_zero_and_div ht] with n hs' ht'
  have t1 := G.le_add4 (G.geodPt z a (s / n)) z (G.geodPt z b (t / n))
  have t2 := G.le_add4 a (G.geodPt z a (s / n)) b
  have h6 := G.le_add4 (G.geodPt z a (s / n)) (G.geodPt z b (t / n)) b
  rw [G.eq137 _ z, geodPt_eq_mul G z a hs'.2, geodPt_eq_mul G z b ht'.2] at t1
  rw [G.eq137 a (G.geodPt ..), geodPt_eq_one_sub G z a hs'.2] at t2
  rw [geodPt_eq_one_sub G z b ht'.2] at h6
  have he : G.d (G.geodPt z a (s / n)) (G.geodPt z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem pow_le_mul_pow_add_mul_add (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.geodPt z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (fn201 q s) (fn201 p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [ne_zero_and_div hs, ne_zero_and_div ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have h6 := mul_le_mul_of_nonneg_left (geodPt_pow_le_one G z q hs' (G.geodPt z p (t / n))) (sq_nonneg (n : ℝ))
  rw [geodPt_eq_mul G z p ht'] at h6
  rw [mul_pow]
  refine h6.trans_eq ?_
  field_simp
  ring

end ZeroZero

end NSEq17

end CoreLib

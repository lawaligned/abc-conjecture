module

public import Arithmetic.CoreLib.Networks.Paired
import Arithmetic.CoreLib.Networks.EqGtPowCardLe
import Arithmetic.CoreLib.Networks.EqGtEqGtElim
import Arithmetic.CoreLib.Networks.RescaleByEqRescaleByMul

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem mul_exp_mul_div {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem aux203 {s R G : ℝ} (hG : 0 < G) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ) (b' : κ' → LabelledNetwork B)
    (a' : ι' → LabelledNetwork B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).field23 ≤ R) (ha : ∀ i, (a i).field23 ≤ R)
    (hb' : ∀ k, (b' k).field23 ≤ R) (ha' : ∀ i, (a' i).field23 ≤ R) [Nonempty A] [Nonempty B] :
    let P := (eqGt20 s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (eqGt20 s b a m).ex F G * (eqGt20 s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨NSAbsInlEq.eqGt_mul_eqGt_le_eqGt_eq_gt F b a m b' a' m' hG, (NSAbsInlEq.eqGt_eq_gt_one_mul_eq_gt F b a m b' a' m' hG hR
    (fun k l => ((b k).norm_le_field l).trans (hb k)) (fun i l => ((a i).norm_le_field l).trans (ha i))
    (fun k l => ((b' k).norm_le_field l).trans (hb' k)) fun i l => ((a' i).norm_le_field l).trans (ha' i)).trans
    (mul_exp_mul_div (mul_nonneg (Network.zero_le14 ..) (Network.zero_le14 ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem paired_mul_eq_paired_mul_paired (s G : ℝ) (t u : LabelledNetwork A) (t' u' : LabelledNetwork B) :
    (paired s (t.mul t') (u.mul u')).ex F G = (paired s t u).ex F G * (paired s t' u').ex F G :=
  NSAbsInlEq.paired_mul_eq_paired_mul_paired F s G t u t' u'
theorem eqGt_eq_gt_eq_gt_eq_exp (s G c d : ℝ) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A) (m : Matrix κ ι ℚ) :
    (eqGt20 s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (eqGt20 s b a m).ex F G := add_comm d c ▸ eqGt_eq_gt_eq2 F b a m d c
theorem paired_piProd_eq_prod_paired {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, LabelledNetwork (A p)) :
    (paired s (LabelledNetwork.piProd t) (LabelledNetwork.piProd u)).ex F G = ∏ p, (paired s (t p) (u p)).ex F G := NSAbsInlEq.paired_piProd_eq_prod_paired F s G t u
theorem eqGt_unit_eq_gt_eq_gt_one {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : LabelledNetwork A)
    (a : ι → LabelledNetwork A) : (eqGt20 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (eqGt20 s (fun _ : Unit => LabelledNetwork.piProd fun _ : P => t) (fun f : P → ι => LabelledNetwork.piProd fun p => a (f p))
        fun _ _ => 1).ex F G := NSAbsInlEq.eqGt_unit_eq_gt_eq_gt_one F hG t a
theorem paired_add_paired_eqEq_mul_paired_eqEq (s s' : ℝ) (t u : LabelledNetwork A) :
    (paired (s + s') t u).Eq16 ((paired s (LabelledNetwork.eqEq8 A) u).mul ((paired s' t (LabelledNetwork.eqEq8 A)).shift !₂[0, s])) :=
  NSAbsInlEq.paired_add_paired_eqEq_mul_paired_eqEq s s' t u

theorem paired_eqEq_mul_paired (s : ℝ) (τ u : LabelledNetwork A) : (paired s τ u).Eq16 ((paired s (LabelledNetwork.eqEq8 A) u).mul
    ((paired 0 τ (LabelledNetwork.eqEq8 A)).shift !₂[0, s])) := by
  simpa only [add_zero] using paired_add_paired_eqEq_mul_paired_eqEq s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {t : R → ∀ σ, LabelledNetwork (𝒜 σ)} {u' : C' → ∀ σ, LabelledNetwork (ℬ σ)} {t' : R' → ∀ σ, LabelledNetwork (ℬ σ)}

theorem FintypeImpTag5.mul (hs : 0 < s) {r : FintypeImpTagNamespace C R} {r' : FintypeImpTagNamespace C' R'} {r₂ : FintypeImpTagNamespace (C × C') (R × R')} (h : FintypeImpTag5 F 𝒰 s u t r)
    (h' : FintypeImpTag5 F 𝒰 s u' t' r')
    (h₂ : FintypeImpTag5 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : TendstoEqGt 𝒰 u) (ht : TendstoEqGt 𝒰 t) (hu' : TendstoEqGt 𝒰 u') (ht' : TendstoEqGt 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := NSZeroEq2.tendsto_zero_and_zero hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', x2, x3, ha', hb'⟩ := NSZeroEq2.tendsto_zero_and_zero hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← NSAuxEq.mul_eq_mul_add2] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (NSZeroEq2.tendsto_eq_gt_mul_exp_mul_div (s := s) hQ (by simpa using hρ.add x2)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact NSAbsInlEq.eqGt_eq_gt_one_mul_eq_gt F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (x3 σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (x3 σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (x3 σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact NSAbsInlEq.eqGt_mul_eqGt_le_eqGt_eq_gt F _ _ m _ _ m' hs

private theorem FintypeImpTag5.fintypeImp8 (hs : 0 < s) {r : FintypeImpTagNamespace C R} (h : FintypeImpTag5 F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : Network, Y.T ≠ 0 ∧ Y.fn243 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).Eq16 (NSAbsInlEq.field38 (t t₀ σ) Y)) : r.FintypeImpTag4 τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (NSZeroEq2.tendsto_eq_gt_mul_exp_mul_div (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, fn94, hq, hi⟩
  rw [e, e]
  refine (NSAbsInlEq.eqGt_eq_gt_elim F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((eqGt38 ?_ (fun _ => LabelledNetwork.Eq16.aux37 _) m).le257 F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(LabelledNetwork.Eq16.aux37 _).up (add_le_of_nonpos_right fn94), LabelledNetwork.Eq16.aux37 _]

omit [𝒰.NeBot] in
private theorem ne_zero_and_le {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (LabelledNetwork.eqEq8 _).Eq16 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).mul2 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : Network, Y.T ≠ 0 ∧ Y.fn243 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).field23) ∧ (t τ σ).Eq16 (NSAbsInlEq.field38 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, fn94, hq, h⟩ := NSAbsInlEq.aux448 F (t τ σ) (t τ σ).zero_le_field2 (t τ σ).norm_le_field
  exact ⟨Y, hY, fn94.trans_le hg, hq, h.trans (NSAbsInlEq.field181 h₀ Y)⟩

theorem FintypeImpTag5.fintypeImp5 (hs : 0 < s) {r : FintypeImpTagNamespace C R} (h : FintypeImpTag5 F 𝒰 s u t r) (ht : TendstoEqGt 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (LabelledNetwork.eqEq8 _).Eq16 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mul2 F ≤ 0) : r.FintypeImpTag4 τ t₀ :=
  h.fintypeImp8 F hs (ht τ) (fun σ => (t τ σ).zero_le_field2) (ne_zero_and_le F h₀ hg)

theorem FintypeImpTag5.fintypeImp6 (hs : 0 < s) {powMulAddPowAdd : C → ∀ σ, LabelledNetwork (𝒜 σ × ℬ σ)} {r₂ : FintypeImpTagNamespace C (R × R')}
    (h : FintypeImpTag5 F 𝒰 s powMulAddPowAdd (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoEqGt 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (LabelledNetwork.eqEq8 _).Eq16 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mul2 F ≤ 0) (k : R') :
    r₂.FintypeImpTag4 (τ, k) (t₀, k) :=
  h.fintypeImp8 F hs (ht τ) (fun σ => (t τ σ).zero_le_field2) ((ne_zero_and_le F h₀ hg).mono
    fun _ ⟨Y, hY, fn94, hq, hi⟩ => ⟨Y, hY, fn94, hq, (hi.mul (LabelledNetwork.Eq16.aux37 _)).trans (NSAbsInlEq.field_mul_field_mul ..)⟩)
theorem FintypeImpTag5.fintypeImp7 (hs : 0 < s) {powMulAddPowAdd : C → ∀ σ, LabelledNetwork (𝒜 σ × ℬ σ)} {r₂ : FintypeImpTagNamespace C (R × R')}
    (h : FintypeImpTag5 F 𝒰 s powMulAddPowAdd (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoEqGt 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (LabelledNetwork.eqEq8 _).Eq16 (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).mul2 F ≤ 0) (k : R) :
    r₂.FintypeImpTag4 (k, τ) (k, t₀) :=
  h.fintypeImp8 F hs (ht τ) (fun σ => (t' τ σ).zero_le_field2) ((ne_zero_and_le F h₀ hg).mono
    fun _ ⟨Y, hY, fn94, hq, hi⟩ => ⟨Y, hY, fn94, hq, ((LabelledNetwork.Eq16.aux37 _).mul hi).trans (NSAbsInlEq.mul_field_mul ..)⟩)

theorem FintypeImpMatrix.FintypeImpTag4.fintypeImp30 {r : FintypeImpTagNamespace C R} {u u₀ : C} (h : r.aux27.FintypeImpTag4 u u₀) : r.FintypeImpTag3 u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [NSAuxEq.eq484] using NSAuxEq.fintypeImp34 h b a m c

end CoreLib.Networks

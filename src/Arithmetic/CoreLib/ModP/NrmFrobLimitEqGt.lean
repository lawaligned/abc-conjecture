module

public import Arithmetic.CoreLib.ModP.CardSubPowMul
import Arithmetic.CoreLib.ModP.Eqv2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine

theorem nrm_smul_pow_eq {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : Struct39 n n' x) (a b : ℝ≥0) :
    nrm (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = nrm x ^ 2 + 2 * (a - b) * inner_ x n + (a - b) ^ 2 * nrm n ^ 2 := by
  have hn : Struct39 n n' (a • n) := (struct50 h).smul a
  have h₁ : inner_ (x ⊞₂ a • n) n + inner_ (x ⊞₂ a • n) n' = 0 := Struct39.box h hx hn
  have h₂ := Struct39.inner__eq_inner__add_inner_2 h hx hn
  rw [inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, inner__eq_inner_, inner__eq_inner_ n x] at h₂
  rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, (nrm_eq_nrm_and h).1,
    show inner_ (x ⊞₂ a • n) n' = -(inner_ x n + a * nrm n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → bool2 M} {n n' : bool2 M}

omit [Infinite K] in
theorem pred_iff_struct (h : RFiltration.Opposite n n') {x : bool2 M} : RFiltration.Pred64 n n' x ↔ Struct39 n n' x := h.eq_pred_iff x
omit [Infinite K] in
theorem opposite8 (h : RFiltration.Opposite n n') : RFiltration.Opposite n' n := (eq70 _ _).trans h

theorem inner__frobLimit_eq_sum_mem_inner_ (h : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (s) :
    inner_ (frobLimit p N z s) n = ∑ v ∈ N, inner_ (z v) n := by
  have h₁ := sum_mem_inner__le2 p N z s n
  have h₂ := sum_mem_inner__le2 p N z s n'
  have h₃ := h.inner__inner__le (frobLimit p N z s)
  have h₄ : ∑ v ∈ N, inner_ (z v) n + ∑ v ∈ N, inner_ (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v fn94 => (h.eq_pred_iff _).1 (hk v fn94)
  linarith

theorem nrm_frobLimit_eq_gt_smul_pow_eq (h : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    nrm (frobLimit p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = nrm (frobLimit p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, inner_ (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * nrm n ^ 2 := by
  have hk' : ∀ v ∈ N, RFiltration.Pred64 n' n (z v ⊞₂ a v • n) := fun v fn94 => (pred_iff_struct (opposite8 h)).2
    (Struct39.box h ((pred_iff_struct h).1 (hk v fn94)) ((struct50 h).smul _)).symm
  rw [frobLimit_eq_gt_smul p N _ s (opposite8 h) hk' b, frobLimit_eq_gt_smul p N z s h hk a,
    nrm_smul_pow_eq h ((pred_iff_struct h).1 (pred_frobLimit2 p N z s h hk)), inner__frobLimit_eq_sum_mem_inner_ h hk]

section Sec92
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_mem_eq_one (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum4 (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v fn94 => ite_eq_right (Finset.ne_of_mem_erase fn94), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem nrm_frobLimit_le_sum (h : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    nrm (frobLimit p N z s) ≤ ∑ v ∈ N.erase a, nrm (z v ⊞₂ c • n) := by
  set u : OnePoint K → bool2 M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, RFiltration.Pred64 n n' (u v) := fun v fn94 => (pred_iff_struct h).2 <| by
    simp only [hu]
    split_ifs
    exacts [struct_zero3 _ _, Struct39.box h ((pred_iff_struct h).1 (hk v fn94)) ((struct50 h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v fn94
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (Struct39.aux340 (smul_zero2 h c) (x := z v) (((pred_iff_struct h).1 (hk v fn94)).smul8 c)).symm
  have h₁ := nrm_frobLimit_eq_gt_smul_pow_eq (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← frobLimit_eq_frobLimit2 p N z _ s e, sum_mem_eq_one ha, sum4 ha, hc] at h₁
  have h₂ : nrm (frobLimit p N z s) = nrm (frobLimit p N u s) :=
    (sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by simpa using h₁)
  refine h₂.trans_le ((nrm_frobLimit_le_sum_mem_nrm p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, nrm_zero_eq_zero, zero_add]
  exact Finset.sum_congr rfl fun v fn94 => congrArg nrm (ite_eq_right (Finset.ne_of_mem_erase fn94))

theorem nrm_frobLimit_pow_le {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, nrm (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → inner_ (z v) (z v') = t) (s) :
    nrm (frobLimit p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := FinSystem.oppositeInner M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := nrm_frobLimit_le_sum (p := p) (z := fun v => d.unit2 (z v)) hd.opposite2 (fun v _ => hd.pred5 _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have h6 : ∀ v ∈ N.erase a, nrm (d.unit2 (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.unit2 (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v fn94
    have x2 := Finset.mem_of_mem_erase fn94
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, hd.inner__eq, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, mul_pow, hm v x2, hm a ha,
      ht v x2 a ha (Finset.ne_of_mem_erase fn94)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have h8 : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (h6 b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v fn94 => by rw [hr, ← h6 v fn94, Real.sqrt_sq (zero_le_nrm _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc nrm (frobLimit p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (zero_le_nrm _) ((nrm_frobLimit_le_nrm_frobLimit_eq_gt p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, h8]; field_simp

theorem nrm_frobLimit_pow_eq (h : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (h0 : ∀ v ∈ N, inner_ (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    nrm (frobLimit p N y s) ^ 2 = nrm (frobLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * nrm n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v fn94
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v fn94 hva]
  rw [frobLimit_eq_frobLimit2 p N y _ s e, nrm_frobLimit_eq_gt_smul_pow_eq h hk, sum_mem_eq_one ha, sum4 ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end Sec92

omit [Infinite K] in
theorem unit_eq9 (hM : M.totalOf = 1) {b b' : bool2 M} (h : RFiltration.Opposite b b') :
    ∃ (M' : FinSystem.{0} K) (φ : M.toLatticeSystem.Hom M'.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A)
      (c : FinSystem.FintypeSubImp M M'), FinSystem.OppositeInner_Eq c b (FinSystem.fn101 φ hφ b') ∧
        ∀ x, RFiltration.Pred64 b b' x → c.unit2 x = FinSystem.fn101 φ hφ x := by
  let a : SysAction PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, fintypeMatrix2 _ _ := rfl, fintypeMatrix3 _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, dimOf _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := unit_eq_unit_of_exists_struct (Struct25.eq9 ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.dimOf Unit, c.toFintypeSubImp, h₁, h₂⟩

theorem nrm_frobLimit_eq_gt (hM : M.totalOf = 1) {m : ℝ} (hy : MemNeImp N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, inner_ (z v) (y v') = 0) (s) :
    nrm (frobLimit p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ nrm (frobLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.opposite2 a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := unit_eq9 hM ho
  have h6 : ∀ v ∈ N, RFiltration.Pred64 (y a) (y b) (z v) := fun v fn94 =>
    (ho.eq_pred_iff _).2 (by rw [h0 v fn94 a ha, h0 v fn94 b hb, add_zero])
  have h8 : c.unit2 (y a) = FinSystem.fn101 φ hφ (y a) := hi _ ((pred_iff_struct ho).2 (struct50 ho))
  have fn197 : ∀ v ∈ N, v ≠ a → c.unit2 (y v) = FinSystem.fn101 φ hφ (y b) := fun v fn94 hva => by
    have hav := hy.opposite2 a ha v fn94 hva.symm
    have h₁ := (opposite_unit_and_pred_unit_and_pred hc hav ((pred_iff_struct hav).2 (struct50 hav))).1
    exact hc.opposite2.aux340 (hc.pred5 _) ((pred_iff_struct hc.opposite2).2 (struct50 (opposite8 hc.opposite2)).symm)
      (Eq.trans (opposite8 h₁) (Eq.symm (opposite8 hc.opposite2)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.unit2 (y v) = FinSystem.fn101 φ hφ (y u) →
      c.unit2 (z v ⊞₂ y v) = FinSystem.fn101 φ hφ (z v) ⊞₂ FinSystem.fn101 φ hφ (y u) := fun v fn94 u hu e => by
    rw [unit_eq_unit14 c (by rw [hi _ (h6 v fn94), e, inner__eq_inner_15, h0 v fn94 u hu, h0 v fn94 v fn94]), hi _ (h6 v fn94), e]
  have h₁ := nrm_frobLimit_pow_eq (p := p) (z := fun v => FinSystem.fn101 φ hφ (z v)) (y := fun v => c.unit2 (z v ⊞₂ y v))
    ((opposite10 φ hφ).2 ho) (fun v fn94 => (pred82 φ hφ).2 (h6 v fn94))
    (fun v fn94 => (inner__eq_inner_15 φ hφ _ _).trans (h0 v fn94 a ha)) ha (box a ha a ha h8)
    (fun v fn94 hva => box v fn94 b hb (fn197 v fn94 hva)) s
  rw [frobLimit_eq_gt_eq2, nrm_eq_nrm16, nrm_eq_nrm16, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (zero_le_nrm _) (nrm_frobLimit_le_nrm_frobLimit_eq_gt p N _ s c s) 2

end CoreLib.ModP

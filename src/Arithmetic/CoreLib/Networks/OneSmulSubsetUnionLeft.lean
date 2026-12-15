module

public import Arithmetic.CoreLib.Networks.NormZeroPlaneNorm
public import Arithmetic.CoreLib.Networks.OneDefFintype

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq4

variable {I I' : Finset BitIdx} {x x' : VarPath BitIdx} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def oneSmulSubset_union_left (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : CMFieldProperties (I ∪ I') j) :
    CMFieldProperties I j × CMFieldProperties I' j :=
  ((g c).1 • ω.eq52 subset_union_left, (g c).2 • ω.eq52 subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem injective_oneSmul_cMFieldProperties_union (c : Fin m) : Function.Injective (oneSmulSubset_union_left g c : CMFieldProperties (I ∪ I') j → _) := fun _ _ h =>
  CMFieldProperties.injective_split subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem smul_eq_smul_iff_eq (σ : Equiv.Perm (Fin (2 ^ j))) (Y : VarT BitIdx) (ω ω' : CMFieldProperties I j) :
    (σ • ω).fn225 Y = (σ • ω').fn225 Y ↔ ω.fn225 Y = ω'.fn225 Y := by
  rw [CMFieldProperties.smul_eq_gt_inv, CMFieldProperties.smul_eq_gt_inv]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem add_eq_add_iff (hx : field45 I x) (hx' : field45 I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : CMFieldProperties (I ∪ I') j) :
    ω.fn225 (x.add x' e) = ω'.fn225 (x.add x' e) ↔ (oneSmulSubset_union_left g c ω).1.fn225 (x e) = (oneSmulSubset_union_left g c ω').1.fn225 (x e) ∧
      (oneSmulSubset_union_left g c ω).2.fn225 (x' e) = (oneSmulSubset_union_left g c ω').2.fn225 (x' e) := by
  rw [add_eq10 he, CMFieldProperties.eq_iff_eq_and subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (smul_eq_smul_iff_eq _ _ _ _).symm (smul_eq_smul_iff_eq _ _ _ _).symm

def fn226 (E : Finset ℝ) (j : ℕ) (e : E) : Plane := !₂[e * logRatio j, 0]

structure Struct11 (I I' : Finset BitIdx) (E : Finset ℝ) (x x' : VarPath BitIdx) : Prop where
  on : field45 I x
  field137 : field45 I' x'
  sub : existsMemZeroFilter x ⊆ E
  sub' : existsMemZeroFilter x' ⊆ E
  sub_add : existsMemZeroFilter (x.add x') ⊆ E

private theorem mul_logRatio_eqOption (hx : x.IsTame) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    Eq7 (R * logRatio j) (eqOptionEqRecCMFieldProperties I j x E) (eqOptionExistsMemAbbrev I j x) :=
  eqOption_existsFintype_and_existsFintype hx (memZero_existsMem hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (zero_lt_logRatio j).le

private theorem eqOption_field_le_mul_logRatio (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (eqOptionEqRecCMFieldProperties I j x E).field23 ≤ R * logRatio j :=
  eqOption_field_le_mul hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem eqOption_mul_eqOption_field (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((eqOptionEqRecCMFieldProperties I j x E).mul (eqOptionEqRecCMFieldProperties I' j x' E)).field23 ≤ R * logRatio j :=
  (LabelledNetwork.mul_field_eq_max _ _).trans_le (max_le (eqOption_field_le_mul_logRatio hR hE) (eqOption_field_le_mul_logRatio hR hE))

private theorem existsAnd_fin_mul_logRatio (h : Struct11 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties I j × CMFieldProperties I' j) × Fin n → CMFieldProperties (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, oneSmulSubset_union_left g (φ β).2 (φ β).1 = β.1)
    (hδ : |logRatioDivMul (x.add x') (I ∪ I') j - (logRatioDivMul x I j + logRatioDivMul x' I' j)| ≤ δ) (c : ℝ) :
    ExistsAndPushMul φ (Fin m) (fn226 E j) δ (R * logRatio j) (((eqOptionExistsMemAbbrev I j x).mul (eqOptionExistsMemAbbrev I' j x')).up c)
      ((eqOptionExistsMemAbbrev (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((eqOption h.sub).mul (eqOption h.sub')).up le_rfl, ?_,
    (mul_logRatio_eqOption (h.on.add h.field137).1.1 hE).up c, eqOption_mul_eqOption_field hR hE, eqOption_field_le_mul_logRatio (x := x.add x') (I := I ∪ I') hR hE⟩
  refine pushMul hφ (fun β => (φ β).2) _ (((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).mul (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _)).up c)
    ((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.fn225 (x.add x' e) = (φ β').1.fn225 (x.add x' e) →
        β.1.1.fn225 (x e) = β'.1.1.fn225 (x e) ∧ β.1.2.fn225 (x' e) = β'.1.2.fn225 (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (add_eq_add_iff h.on h.field137 (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -logRatioDivMul x I j + -logRatioDivMul x' I' j + c ≤ -logRatioDivMul (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem existsAnd_fin_mul_logRatio_eqOption_union_add (h : Struct11 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties (I ∪ I') j × Fin m → (CMFieldProperties I j × CMFieldProperties I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = oneSmulSubset_union_left g β.2 β.1)
    (hδ : |logRatioDivMul (x.add x') (I ∪ I') j - (logRatioDivMul x I j + logRatioDivMul x' I' j)| ≤ δ) (c : ℝ) :
    ExistsAndPushMul φ (Fin m) (fn226 E j) δ (R * logRatio j) ((eqOptionExistsMemAbbrev (I ∪ I') j (x.add x')).up c)
      (((eqOptionExistsMemAbbrev I j x).mul (eqOptionExistsMemAbbrev I' j x')).up c) := by
  refine ⟨_, _, (eqOption h.sub_add).up le_rfl, ?_,
    ((mul_logRatio_eqOption h.on.1.1 hE).mul (mul_logRatio_eqOption h.field137.1.1 hE)).up c, eqOption_field_le_mul_logRatio (x := x.add x') (I := I ∪ I') hR hE,
    eqOption_mul_eqOption_field hR hE⟩
  refine pushMul hφ (fun β => β.2) _ ((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).up c)
    (((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).mul (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (add_eq_add_iff (g := g) h.on h.field137 (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -logRatioDivMul (x.add x') (I ∪ I') j + c ≤ -logRatioDivMul x I j + -logRatioDivMul x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem abs_logRatio_one_add (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → VarPath BitIdx × VarPath BitIdx)
    (hz : ∀ i, field45 I (z i).1 ∧ field45 I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, Struct11 I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |logRatioDivMul ((z i).1.add (z i).2) (I ∪ I') j -
        (logRatioDivMul (z i).1 I j + logRatioDivMul (z i).2 I' j)| ≤ C * (logRatio j * (j + 1)) := by
  choose C hC using fun i => of_exists_union hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => existsMemZeroFilter (z i).1 ∪ existsMemZeroFilter (z i).2 ∪ existsMemZeroFilter ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => existsMemZeroFilter (z i).1 ∪ existsMemZeroFilter (z i).2 ∪ existsMemZeroFilter ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact zero_lt22 hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := zero_lt_logRatio j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_sub_log_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_mul_add {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem exp_log_add_mul {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (logRatio j * (j + 1))) +
      2 * Real.pi * (R * logRatio j) * (C' * (j + 1)) + 14 * (R * logRatio j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_eq_gt_logRatio.const_mul (2 * C))).add
    (tendsto_eq_gt_logRatio.const_mul (2 * Real.pi * R * C'))).add (tendsto_logRatio_zero.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem aux225 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (VarPath BitIdx × VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx × VarPath BitIdx)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, field45 I (b k).c.1 ∧ field45 I' (b k).c.2) (ha : ∀ i, field45 I (a i).c.1 ∧ field45 I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (eqGt20 1 (fun k => (eqOptionExistsMemAbbrev (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (eqOptionExistsMemAbbrev (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (eqGt20 1 (fun k => ((eqOptionExistsMemAbbrev I j (b k).c.1).mul (eqOptionExistsMemAbbrev I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((eqOptionExistsMemAbbrev I j (a i).c.1).mul (eqOptionExistsMemAbbrev I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, x2⟩ := abs_logRatio_one_add hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := zero_lt_and_le_of_exists_add (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have fn230 : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using fn230.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (fn230.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), exp_log_add_mul hη f₁ C R C' L,
    exp_log_add_mul hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := CMFieldProperties.nonempty6 hj'
  have := CMFieldProperties.nonempty6 ((card_le_card subset_union_left).trans hj')
  have := CMFieldProperties.nonempty6 ((card_le_card subset_union_right).trans hj')
  let S : CMFieldProperties I j × CMFieldProperties I' j → Finset (Fin n) := fun y => {c | ∃ ω, oneSmulSubset_union_left g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, oneSmulSubset_union_left g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : CMFieldProperties I j × CMFieldProperties I' j := Classical.arbitrary _
  have h6 : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have h8 : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 h6
  have := Fin.pos_iff_nonempty.1 h8
  have h9 : 0 ≤ R * logRatio j := mul_nonneg hR (zero_lt_logRatio j).le
  have hq : ∀ e, ‖fn226 E j e‖ ≤ R * logRatio j := fun e => (norm_zero_plane_norm _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (zero_lt_logRatio j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (zero_lt_logRatio j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_mul_add h8 hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := fin_injective_and_one (oneSmulSubset_union_left g) injective_oneSmul_cMFieldProperties_union S hS fun y => (hcov' y).2
    refine (eqGt_one_le_exp F hφ h9 hq
      (fun k => existsAnd_fin_mul_logRatio_eqOption_union_add (x2 (.inl k)).1 hR hE hφ hg ((x2 (.inl k)).2 j hj') _)
      (fun i => existsAnd_fin_mul_logRatio_eqOption_union_add (x2 (.inr i)).1 hR hE hφ hg ((x2 (.inr i)).2 j hj') _) m
      (log_sub_log_le (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (Network.zero_le14 _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := fin_injective_and_one_of_exists_fin (oneSmulSubset_union_left g) S hS fun y => (hcov' y).1
    refine (eqGt_one_le_exp F hφ h9 hq
      (fun k => existsAnd_fin_mul_logRatio (x2 (.inl k)).1 hR hE hφ hg ((x2 (.inl k)).2 j hj') _)
      (fun i => existsAnd_fin_mul_logRatio (x2 (.inr i)).1 hR hE hφ hg ((x2 (.inr i)).2 j hj') _) m
      (log_sub_log_le (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (Network.zero_le14 _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end CoreLib.Networks.NSEq4

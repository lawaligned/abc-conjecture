module

public import Arithmetic.CoreLib.Networks.SumLogCardDefImp
public import Arithmetic.CoreLib.Networks.IsCompactMemAbsMem

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSSumMemLog
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section sub2
variable {P : Type}

def sub2 (F : ImpZeroImp P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (defSumLogStruct T y) - absExistsZero F ℓ G T y

variable {F : ImpZeroImp P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h6 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h6

theorem sub_eq_sub7 (h : ExistsImpAndExistsImpTheoremImp S T) (hT : T ≠ 0) : sub2 F ℓ G S y = sub2 F ℓ G T y := by
  rw [sub2, sub2, F.congr h,
    le_antisymm (aux333 hℓ hG h6 h.1 (ne_zero32 h hT)) (aux333 hℓ hG h6 h.2 hT)]

theorem sub_le_sub_tensorProd (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    sub2 F ℓ G S y ≤ sub2 F ℓ G (tensorProd S T) y := by
  rw [sub2, sub2, F.mul _ _ y hS hT]
  linarith [absExists_tensorProd_le_absExists hℓ hG h6 hS hT, le216 hℓ hG h6 hint hT]

theorem sub_tensorProd_le_sub {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → FinImpFinsetFinImp V} {w : FinImpFinsetFinImp V}
    (hw : ExistsImpAndExistsImpTheoremImp w.fn161 (aux3 fun i => (z i).fn161)) (hS : S ≠ 0) (i : ι) :
    sub2 F ℓ G (tensorProd S (z i).fn161) y ≤ sub2 F ℓ G (tensorProd S w.fn161) y := by
  let r := aux3 fun k : {k // k ≠ i} => (z k).fn161
  have hr : r ≠ 0 := aux_ne_zero fun k => (z k).ne_zero47
  have hsplit : ExistsImpAndExistsImpTheoremImp (aux3 fun i => (z i).fn161) (tensorProd (z i).fn161 r) :=
    ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : ExistsImpAndExistsImpTheoremImp (tensorProd (tensorProd S (z i).fn161) r) (tensorProd S w.fn161) := existsImp20 (existsImp_tensorProd4 ..)
    (existsImp_tensorProd ⟨ExistsImpEqGtDef.aux37 S, ExistsImpEqGtDef.aux37 S⟩ (existsImp13 (existsImp20 hw hsplit)))
  rw [← sub_eq_sub7 hℓ hG h6 he (tensorProd_ne_zero hS w.ne_zero47)]
  exact sub_le_sub_tensorProd hℓ hG h6 (tensorProd_ne_zero hS (z i).ne_zero47) hr (Integral.aux3 fun k => (z k).integral3)

end sub2

theorem defSum_eq_defSum (F G : Flat) (z : FinImpFinsetFinImp V) (y : V → Plane) : F.val (defSumLogStruct z.fn161 y) = G.val (defSumLogStruct z.fn161 y) := by
  rw [FinImpFinsetFinImp.fn161, F.aux3 _ fun _ => allEq_eq_ne_zero _, G.aux3 _ fun _ => allEq_eq_ne_zero _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.defSum_allEq_eq_gt, G.defSum_allEq_eq_gt]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [ImpZeroImp.g, ImpZeroImp.g, F.impFintypeDecidableEqFintypeImp _ _ fun u => hS.elim u, G.impFintypeDecidableEqFintypeImp _ _ fun u => hS.elim u]
  · rw [F.eq_halfPerimeter, G.eq_halfPerimeter]

private theorem le42 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem le44 {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem aux131 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {arg77 Wo : V → Type} [∀ v, Fintype (arg77 v)] [∀ v, Fintype (Wo v)] {O : (∀ v, arg77 v × Wo v) → ℚ}
  {y : V → Plane} {ord : V → ℕ} {r3 h j c G : ℝ}

private def arrowProdEquivProdArrowSymmOmit (n : ℕ) (v : V) : (Fin n → arg77 v) × (Fin n → Wo v) ≃ (Fin n → arg77 v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (arg77 v)] [∀ v, Fintype (Wo v)] in
private theorem eq_powerOf_eq_gt (n : ℕ) (x) : fn32 n O x = powerOf n O fun v => arrowProdEquivProdArrowSymmOmit n v (x v) := rfl

private theorem defSum_eq_mul_defSum (F : ImpZeroImp Plane) (n : ℕ) : F.val (defSumLogStruct (fn32 n O) y) = n * F.val (defSumLogStruct O y) := by
  rw [F.congr (ExistsImpAndExistsImpTheoremImp.existsImp12 _ (eq_powerOf_eq_gt n)), F.pow]

private theorem imp_defSum_sub_mul {F : ImpZeroImp Plane} (h0 : O ≠ 0) (h8 : 0 < r3) (i1 : Imp O y (F.val (defSumLogStruct O y) - r3) c)
    {n : ℕ} (hn : 1 ≤ n) : Imp (fn32 n O) y (F.val (defSumLogStruct (fn32 n O) y) - r3) (n * c) := by
  intro G hG
  refine fintypeDecidable23 _ (eq_powerOf_eq_gt n) ((i1 G ?_).powerOf h0 n)
  rw [defSum_eq_mul_defSum, defSum_eq_mul_defSum] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem sumLog_eq_gt_fin (n : ℕ) : sumLogCardDefImp (fun v => Fin n → Wo v) = n * sumLogCardDefImp Wo := by
  simp [sumLogCardDefImp, mul_sum]

variable (C : SetFlatClosed) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : ExistsImpZero O ord h) (h8 : 0 < r3)
  (hj : 0 ≤ j) (i1 : Imp O y (C.F.val (defSumLogStruct O y) - r3) (sumLogCardDefImp Wo - j)) (hG : Flat.halfPerimeter y ≤ G) (h6 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh h8 hj i1 hG h6 hS

private theorem one_sub_mul_sum_mem_log_mul {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfPerimeter y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (sub2 C.F.toImpZeroImp ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.eq_halfPerimeter y).trans_le hG
  have x2 := (eventually_all_finset S).2 fun ℓ hℓ => Networks.imp_integral_and_exists_sub (hS ℓ hℓ) hg h6 hO h0 hκ.1
  filter_upwards [x2, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU x3 hb h9 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, x4, x5⟩ := aux131 (mul_nonneg n.cast_nonneg hj)
  have he := ExistsImpAndExistsImpTheoremImp.existsImp12 _ (eq_powerOf_eq_gt (O := O) n)
  have core := one_sub_mul_sum C (he.1.integral3 (hO.powerOf n)) (ne_zero32 he (powerOf_ne_zero h0 n)) y (hh.fn32 n) h8
    (imp_defSum_sub_mul h0 h8 i1 hn1) hR ((sumLog_eq_gt_fin n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => arrowProdEquivProdArrowSymmOmit n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => x3 ℓ hℓ _, fun x6 => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (sub2 C.F.toImpZeroImp ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : ExistsImpAndExistsImpTheoremImp (fun x => U ℓ fun v => arrowProdEquivProdArrowSymmOmit n v (x v)) (U ℓ) := ExistsImpAndExistsImpTheoremImp.existsImp12 _ fun _ => rfl
    rw [C.F.congr hU', defSum_eq_mul_defSum]
    exact h9 ℓ hℓ (hU'.1.eq52.ne_zero14 x6)

private theorem sum_mem_log_mul_sub_tov412880_le : ∑ ℓ ∈ S, Real.log ℓ * sub2 C.F.toImpZeroImp ℓ G O y ≤ h + j := by
  refine le44 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.halfPerimeter y * Real.log 4 + 1) / κ
  have hη : Flat.halfPerimeter y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine le42 (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((one_sub_mul_sum_mem_log_mul C hO h0 hh h8 hj i1 hG h6 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (sub2 C.F.toImpZeroImp ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * sub2 C.F.toImpZeroImp ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem ExistsImpFintypeImpExistsImp.sum_mem_log_mul_sub_tov412880_le (C : SetFlatClosed) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → Plane} {ord : V → ℕ} {r3 h j G : ℝ} (h8 : 0 < r3) (hj : 0 ≤ j) (hG : Flat.halfPerimeter y ≤ G)
    (h6 : 0 < G) (h9 : ExistsImpFintypeImpExistsImp T y ord h j {F | C.F.val (defSumLogStruct T y) - r3 ≤ F.val (defSumLogStruct T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * sub2 C.F.toImpZeroImp ℓ G T y ≤ h + j := by
  obtain ⟨arg77, Wo, _, _, O, he, hh, i1⟩ := h9
  have i2 : Imp O y (C.F.val (defSumLogStruct O y) - r3) (sumLogCardDefImp Wo - j) := fun F hF =>
    i1 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (NSSumMemLog.sum_mem_log_mul_sub_tov412880_le C (he.1.integral3 hT) (ne_zero32 he h0) hh h8 hj i2 hG h6 hS)
  rw [sub_eq_sub7 (hS ℓ hℓ) ((C.F.eq_halfPerimeter y).trans_le hG) h6 he h0]

end CoreLib.Networks.NSSumMemLog

import Arithmetic.Assembly.NSAddMonoidAlgebra.MapEqGtPowProd

open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem Arithmetic2.Assembly.NSAddMonoidAlgebra
open CoreLib.JetTheory.TransferProp (Fpbar Eq6 fn216)
open CoreLib.JetTheory.Jet (Mon VarT Alg weightEqGt indWt)

noncomputable section
namespace Arithmetic2.Assembly

section Struct54
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : FinSystemZeroFpbarVarTDep p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem weight_eq_sub_eq_sub_weight {V : Type} [AddCommGroup V] (wt : VarT dep → V) (a : Mon dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem sumMem_eq_gt_sub {V : Type} [AddCommGroup V] (wt : VarT dep → V)
    (S : Finset (VarT dep)) (t : VarT dep → ℕ) :
    sumMemSmul (fun β => -wt β) S t = -sumMemSmul wt S t := by
  simp [sumMemSmul]

omit [Fact p.Prime] [Fintype ι] in
private theorem weight_eq2 (a : Mon dep) (l : ι) :
    Finsupp.weight (fn96 p) a l = weightEqGt p (indWt {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, fn96, weightEqGt, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem sumMem_empty_eq_sum (t : VarT dep → ℕ) (l : ι) :
    sumMemSmul (fn96 p) ∅ t l = ∑ β ∈ fn216 dep {l}, divPowOne p t β := by
  simp only [sumMemSmul, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, fn96, fn216,
    Finset.sum_filter, divPowOne, indWt]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem weight_eq {β : VarT dep} {s : Mon dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (fn96 p) s = fn96 p β := by
  funext l
  rw [weight_eq2]
  have hb := (Z.memSupport β s hs).2
  simp only [weightEqGt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [fn96, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.memSupport β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem zero_le41 (β : VarT dep) : 0 ≤ fn96 p β := fun l =>
  div_nonneg (by unfold indWt; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem zero_le_weight (a : Mon dep) : 0 ≤ Finsupp.weight (fn96 p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (zero_le41 β) _

omit [Fact p.Prime] in
private theorem zero_le_sumMem9 (S : Finset (VarT dep)) (t : VarT dep → ℕ) :
    0 ≤ sumMemSmul (fn96 p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (zero_le41 β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem weightEq_indWt_le_weightEq (a : Mon dep) (l : ι) : weightEqGt p (indWt {l}) a ≤ weightEqGt p 1 a := by
  simp only [weightEqGt, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold indWt; split_ifs <;> simp

private theorem weightEq_indWt_eq_sum (a : Mon dep) (t : VarT dep → ℕ)
    (h6 : (fn194 Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    weightEqGt p (indWt {l}) a = ∑ β ∈ fn216 dep {l}, divPowOne p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (fn194 Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra h10
    exact h6 (mul_eq_zero2 Z.G fun t' => not_not.1 fun h' => h10 ⟨t', h'⟩)
  have h₁ := mulCoeff_sumMem_empty_sumMem Z h (fn96 p)
    (fun β s hs => (weight_eq Z hs).ge) a t t' ht'
  have h₂ := mulCoeff_sumMem_empty_sumMem Z h (fun β => -fn96 p β)
    (fun β s hs => by rw [weight_eq_sub_eq_sub_weight, weight_eq Z hs]) a t t' ht'
  rw [sumMem_univ_eq_zero, add_zero, add_zero] at h₁ h₂
  rw [sumMem_eq_gt_sub, weight_eq_sub_eq_sub_weight, neg_le_neg_iff] at h₂
  rw [← weight_eq2, ← sumMem_empty_eq_sum]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem coeff_mul_eq_zero (β : VarT dep) (a : Mon dep) (ha : weightEqGt p 1 a ≤ h) :
    (fn194 Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (fn194 Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (mem_dep β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ dep_nodup
  have h10 : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ dep_pairwise_eq_gt
  have h11 := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at h11
  have hdisj := List.disjoint_of_nodup_append h11.2
  have hl₂ : l₂.Nodup := h11.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at h10
  have h14 : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => h10.2.2 j hj β (by simp)
  set T := powOneMul p h β
  set F := sumMemRangePowOneAdd Z h
  have hcomm : Commute (absEqGtOneAbs Z F l₁) (singleZeroRingHomTheoremCarrierEq Z (Z.ϱ (MvPolynomial.X β))) :=
    commute_absEq Z _ _ l₁ fun j hj =>
      commute_sumMem_singleZero Z h (fun e => h11.1.1 (e ▸ hj)) (h14 j hj)
  have h15 : fn194 Z h * singleZeroRingHomTheoremCarrierEq Z (Z.ϱ (MvPolynomial.X β)) =
      singleOneDef Z β * fn194 Z h - absEqGtOneAbs Z F l₂ *
        ((singleOneDef Z β - singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β)) ^ (T + 1) *
          (singleZeroRingHomTheoremCarrierEq Z (slice Z β T) * absEqGtOneAbs Z F l₁)) := by
    have h16 : fn194 Z h = absEqGtOneAbs Z F l₂ * F β * absEqGtOneAbs Z F l₁ := by
      rw [fn194, hL, absEq_add_eq_absEq]; rfl
    rw [h16, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (absEqGtOneAbs Z F l₂), sumMem_mul_singleZero_eq_singleOne_mul_sumMem,
      mul_sub, sub_mul, ← mul_assoc (absEqGtOneAbs Z F l₂) (singleOneDef Z β),
      ← (commute_singleOne Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (absEqGtOneAbs Z F l₂ * ((singleOneDef Z β - singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β)) ^ (T + 1) *
      (singleZeroRingHomTheoremCarrierEq Z (slice Z β T) * absEqGtOneAbs Z F l₁))).coeff a = 0 := by
    refine eq_zero40 Z.G fun t t' => not_not.1 fun h6 => ?_
    set S' := insert β l₁.toFinset
    have h17 : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => h14 γ (by simpa using hγ)
    have hd := fun s hs => not_mem_insert Z h17 (β := β) (s := s) hs
    have hA := (mulCoeff_sumMem_singleOne Z (fn96 p) β S').aux36
      (mulCoeff_sumMem_singleZero_sumMem Z (fn96 p) hd fun s hs => (weight_eq Z hs).ge)
    have hG := mulCoeff_eq_gt_zero (G := Z.G) (zero_le_weight (p := p))
      (zero_le_sumMem9 (p := p) S') (singleZeroRingHomTheoremCarrierEq Z (slice Z β T) * absEqGtOneAbs Z F l₁)
    have hL₂ := mulCoeff_sumMem_union_toFinset Z (fn96 p) F
      (fun γ _ hγ hS => mulCoeff_sumMem_insert_sumMem2 Z h _ (fun s hs => (weight_eq Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [h11.1.2 hγ, hdisj (by simpa using hmem) hγ])
      h10.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h10.2.1.1 b hb, h10.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' h6
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := mem_dep γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, sumMem_univ_eq_zero] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, weight_eq2, fn96] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have h18 : ((T + 1) • (indWt {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, powOneMul, indWt, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [h18] at hl
    have := (weightEq_indWt_le_weightEq a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) h15
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [singleZero_eq_single_zero, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, singleOneDef]
  split_ifs with h19
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [h19] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h19)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem one_add_one_le {β : VarT dep} {s : Mon dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : VarT dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : weightEqGt p 1 s ≤
      Finsupp.weight (fun _ : VarT dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [weightEqGt, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (lt9 Z hs hγ))
  rw [(Z.memSupport β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem sumMem_varT_dep_eq (t : VarT dep → ℕ) :
    sumMemSmul (fun _ : VarT dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [sumMemSmul]

private theorem mulCoeff_varT_dep_eq :
    MulCoeffMul Z.G (fun _ : VarT dep => (1 : ℝ)) (sumMemSmul (fun _ => (1 : ℝ)) ∅)
      (sumMemSmul (fun _ => (1 : ℝ)) Finset.univ)
      (fn194 Z h - absEqGtOneAbs Z (sumMemRange10 Z h) (fn211 dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : VarT dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (one_add_one_le Z hs)
  have := mulCoeff_sumMem_union_toFinset_of_finset_varT Z (fun _ => (1 : ℝ)) (sumMemRangePowOneAdd Z h) (sumMemRange10 Z h)
    (fun β _ hβ hS => mulCoeff_sumMem_insert_sumMem2 Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => mulCoeff_sumMem_insert_sumMem_zero Z h _ β hβ)
    (fun β _ hβ hS => mulCoeff_sumMem_insert_sumMem Z h _ zero_le_one
      (fun s hs => one_add_one_le Z hs) hβ hS)
    (fn211 dep) ∅ dep_nodup (by simp) dep_pairwise_eq_gt (by simp)
  rwa [Finset.empty_union, dep_toFinset_eq_univ] at this

omit [DecidableEq ι] in
private theorem mapEq_dep_eq_symm (u : VarT dep → ℕ) :
    mapEqGtSingleSum (fn211 dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [mapEqGtSingleSum, ← List.sum_toFinset _ dep_nodup, dep_toFinset_eq_univ,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem coeff_symm_mul_eq {a u : VarT dep → ℕ} (hu : ∀ β, u β ≤ powOneMul p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (fn194 Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then mapEqGtPowProd Z (fn211 dep) (fun β => powOneMul p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (fn194 Z h - absEqGtOneAbs Z (sumMemRange10 Z h) (fn211 dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine mul_eq_zero2 Z.G fun t' => not_not.1 fun h6 => ?_
    have key := mulCoeff_varT_dep_eq Z h _ u t' h6
    rw [sumMem_univ_eq_zero, add_zero, Finsupp.weight_eq_sum, sumMem_varT_dep_eq] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (absEqGtOneAbs Z (sumMemRange10 Z h) (fn211 dep)) (fn194 Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← singleZero_eq_single_zero,
    absEq_sumMem_mul_singleZero Z h u _ dep_nodup, ite_eq_left (fun β _ => hu β),
    singleZero_eq_single_zero, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, mapEq_dep_eq_symm]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem aux481 :
    Z.kernel h = Sub.oneComapCompLeft (mapEqGtPowProd Z (fn211 dep) (powOneMul p h)) ⊥ := by
  rw [mapEq_eq_mapEq Z dep_perm_univ_finset]; rfl

private theorem pred_kernel : Z.G.Pred3 (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := mapEq3 Z (fn211 dep) (powOneMul p h)
  rw [aux481]
  exact Z.G.pred63 (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem le_powOne {t : VarT dep → ℕ} (ht : ∀ β, divPowOne p t β ≤ h) (β : VarT dep) :
    t β ≤ powOneMul p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [divPowOne, div_le_iff₀ hk] at this
  rw [powOneMul]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem dimOf_le_sum_mem (F : Finset (VarT dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ powOneMul p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.aux36 ↑F →
    (∀ t ∈ F, S.mapEnd ((fn194 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    dimOf S ≤ ∑ t ∈ F, dimOf (Z.kernel h ⊓ Z.G.aux36 {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.aux_empty_eq_bot, le_bot_iff] at hS
    rw [hS, dimOf_bot_sub_eq, Finset.sum_empty]
  intro a s ha x2 ih h8 S hS h9
  set x := (fn194 Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have h10 : Z.G.prOf ↑(insert a s) = Z.G.π a + Z.G.prOf ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.prOf_union_eq_prOf (by simpa using ha), Z.G.prOf_eq]
  have hxs : x * Z.G.prOf ↑s = 0 := by
    rw [prOf_eq_sum_mem2, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [coeff_symm_mul_eq Z h (h8 u (Finset.mem_insert_of_mem hu)) (x2 u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      mapEqGtPowProd Z (fn211 dep) (fun β => powOneMul p h β - a β) * Z.G.π a := by
    rw [coeff_symm_mul_eq Z h (h8 a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : mapEqGtPowProd Z (fn211 dep) (powOneMul p h) = mapEqGtPowProd Z (fn211 dep) a *
      mapEqGtPowProd Z (fn211 dep) (fun β => powOneMul p h β - a β) := by
    rw [← mapEq_add_eq_mapEq]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (h8 a (Finset.mem_insert_self a s) β)]
  have h11 : mapEqGtPowProd Z (fn211 dep) (powOneMul p h) * Z.G.π a =
      mapEqGtPowProd Z (fn211 dep) a * (x * Z.G.prOf ↑(insert a s)) := by
    rw [h10, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.prOf ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (mem_aux_one_iff_prOf_one_eq Z.G).1 (hS hy)
  have h14 : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.mapEnd x).1 := ⟨y, hy, rfl⟩
    rw [h9 a (Finset.mem_insert_self a s), mem_bot_sub_unit] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, dimOf_eq_dimOf_mapEnd_sub_add_dimOf (Z.G.π a) S]
  refine add_le_add (strictMono_dimOf_sub_imp.monotone (le_inf ?_ ?_))
    (ih (fun t ht => h8 t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [aux481, Sub.mem_oneComap_one_iff, mem_bot_sub_unit]
    funext i
    change (mapEqGtPowProd Z (fn211 dep) (powOneMul p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← mul_one_eq_one, h11, mul_one_eq_one, mul_one_eq_one, hfix y hy i, h14 y hy i, map_zero]
  · rw [Eq6.aux36, Z.G.prOf_eq]
    exact (Sub.galoisConnection_mapEnd_eq_oneComap _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [mem_aux_one_iff_prOf_one_eq]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (mem_bot_sub_unit.1 (Sub.mem_oneComap_one_iff.1 hyk)) i
    rw [h10] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.prOf ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.galoisConnection_mapEnd_eq_oneComap _).monotone_l inf_le_left).trans
      (h9 t (Finset.mem_insert_of_mem ht)).le)

private theorem dimOf_le_dimOf_aux (H : Set (VarT dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, divPowOne p t β ≤ h) (hS : S ≤ Z.G.aux36 H)
    (h9 : ∀ t ∈ H, S.mapEnd ((fn194 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    dimOf S ≤ dimOf (Z.G.aux36 H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (powOneMul p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (VarT dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (le_powOne h (hH t ht) β), ht⟩⟩
  have h8 : ∀ t ∈ F, ∀ β, t β ≤ powOneMul p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS h9 ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (VarT dep → ℕ))) = ↑F := by ext; simp
  calc dimOf S ≤ ∑ t ∈ F, dimOf (Z.kernel h ⊓ Z.G.aux36 {t}) := dimOf_le_sum_mem Z h F h8 S hS h9
    _ = dimOf (Z.kernel h ⊓ Z.G.aux36 ↑F) := by
      rw [← hU, (pred_kernel Z h).dimOf_aux_mem_eq F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = dimOf (Z.G.aux36 ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end Struct54

theorem factPrime90 : FactPrimeFintype4 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (fn194 Z h).coeff
     degree := weightEq_indWt_eq_sum Z h
     linear := coeff_mul_eq_zero Z h
     short := dimOf_le_dimOf_aux Z h }⟩

end Arithmetic2.Assembly

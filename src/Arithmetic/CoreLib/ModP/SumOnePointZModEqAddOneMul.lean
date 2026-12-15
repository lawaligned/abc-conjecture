module

public import Arithmetic.CoreLib.ModP.MapPtEmbEq
public import Arithmetic.CoreLib.ModP.MapPtEmbDef

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K}
namespace NSInvEqAnd

section Sec129
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_onePoint_zMod_eq_add_one : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem sum_onePoint_zMod_eq_add_one_mul (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_onePoint_zMod_eq_add_one, nsmul_eq_mul]; push_cast; rfl
theorem invFun_ptEmb_eq (z : OnePoint (ZMod p) → M.F) (s) : invFunPtEmbVariable p z (ptEmb (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (ptEmb p).injective s)
theorem sum_mem_mapPt_eq_sum_ptEmb {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ mapPtEmbDef p K, F v = ∑ s, F (ptEmb p s) := Finset.sum_map _ _ _
theorem aux310 {P : OnePoint K → Prop} (h : ∀ s, P (ptEmb p s)) : ∀ v ∈ mapPtEmbDef p K, P v := fun v fn94 => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fn94
  exact h s
theorem ptEmb_eq_zero_zMod_eq_zero : ptEmb p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [ptEmb]
theorem ptEmb_eq_infty_eq_infty : ptEmb p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem ptEmb_eq_smul_eq [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    ptEmb (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • ptEmb (K := K) p s := OnePoint.map_smul _ γ s
end Sec129

variable (z z' : OnePoint (ZMod p) → M.F)
theorem mapPt_eq_zero_mapPt : mapPtEmbEq z = zero7 p (mapPtEmbDef p K) (invFunPtEmbVariable p z) := rfl
theorem mapPt_eq_field (t : OnePoint K) : (mapPtEmbEq z).eq20 t = field19 z t := zero_eq_frobLimit ..
theorem leInner_mapPt_invFun_mapPt : DefEqEq.LeInner_ (mapPtEmbDef p K) (invFunPtEmbVariable p z) (mapPtEmbEq z) := leInner_zero2 ..
theorem nrm_mapPt_eq2 : nrm (mapPtEmbEq z) = fn233 z := nrm_zero_eq_nrm ..
theorem sum_mapPt_invFun_eq (ξ : CurveReduction p M) :
    DefEqEq.sum3 (mapPtEmbDef p K) (invFunPtEmbVariable p z) ξ = ∑ s, DefEqEq.eqEq3 (ptEmb p s) (z s) ξ - ξ.fn179 := by
  simp only [DefEqEq.sum3, sum_mem_mapPt_eq_sum_ptEmb, invFun_ptEmb_eq]
theorem dist_mapPt_le_sum : dist (mapPtEmbEq z) (mapPtEmbEq z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_mem_mapPt_eq_sum_ptEmb, invFun_ptEmb_eq] using (leInner_mapPt_invFun_mapPt z).dist_le4 (leInner_mapPt_invFun_mapPt z')
theorem le_sum_nrm : fn233 z ≤ ∑ s, nrm (z s) := by
  simpa only [sum_mem_mapPt_eq_sum_ptEmb, invFun_ptEmb_eq] using! nrm_frobLimit_le_sum_mem_nrm p (mapPtEmbDef p K) (invFunPtEmbVariable p z) OnePoint.infty
theorem le_add_sum_dist2 : fn233 z ≤ fn233 z' + ∑ s, dist (z s) (z' s) := by
  rw [← nrm_mapPt_eq2, ← nrm_mapPt_eq2]
  unfold nrm
  linarith [dist_mapPt_le_sum z z', dist_triangle (mapPtEmbEq z) (mapPtEmbEq z') 0]
theorem field_average_eq_sum (t : OnePoint K) : (field19 z t).average = ∑ s, (z s).average := by
  simpa only [sum_mem_mapPt_eq_sum_ptEmb, invFun_ptEmb_eq] using! frobLimit_average_eq_sum p (mapPtEmbDef p K) (invFunPtEmbVariable p z) t
theorem sum_inner__le_inner_2 (y : M.F) : ∑ s, inner_ (z s) y ≤ inner_ (mapPtEmbEq z) (DefEqEq.fn274 _ y) := by
  have fin : (DefEqEq.fn274 (Struct34.frobIter K p) y).NeDefDefEq := by rw [DefEqEq.NeDefDefEq, DefEqEq.integralStep_eq_zero]; exact ENNReal.zero_ne_top
  simpa only [DefEqEq.sum_eq_sum_mem_inner_, sum_mem_mapPt_eq_sum_ptEmb, invFun_ptEmb_eq, inner__eq_inner_ (DefEqEq.fn274 _ y)] using (leInner_mapPt_invFun_mapPt z).le _ fin
theorem mapPt_eq_gt_eq (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) :
    mapPtEmbEq (fun s => FinSystem.fn101 φ hφ (z s)) = (mapPtEmbEq z).hom φ hφ := zero_eq_gt_eq p (mapPtEmbDef p K) (invFunPtEmbVariable p z) φ hφ
theorem mapPt_eq_gt_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    mapPtEmbEq (fun s => z (γ • s)) = (mapPtEmbEq z).fn217 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (mapPtEmbDef p K).image (γ' • ·) = mapPtEmbDef p K := by
    refine Finset.eq_of_subset_of_card_le (fun v fn94 => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 fn94
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, ptEmb_eq_smul_eq γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine DefEqEq.eq454 _ _ fun t => ?_
  rw [DefEqEq.eq461, mapPt_eq_zero_mapPt, mapPt_eq_zero_mapPt, zero_eq_frobLimit, zero_eq_frobLimit, ← frobLimit_image_smul_eq p _ _ t γ', image]
  refine frobLimit_eq_frobLimit2 p _ _ _ _ (aux310 fun s => ?_)
  have : γ'⁻¹ • ptEmb (K := K) p s = ptEmb p (γ⁻¹ • s) := by rw [ptEmb_eq_smul_eq, map_inv]
  rw [this, invFun_ptEmb_eq, invFun_ptEmb_eq, smul_inv_smul]
theorem mapPt_eq_gt_smul_eq_mapPt_add {n n' : M.F} (hn : RFiltration.Opposite n n') (hk : ∀ s, RFiltration.Pred64 n n' (z s)) (t : ℝ≥0) :
    mapPtEmbEq (fun s => z s ⊞₂ t • n) = mapPtEmbEq z ⊞₂ DefEqEq.fn274 _ (((p + 1) * t) • n) := by
  have := zero_eq_gt_smul p (mapPtEmbDef p K) (invFunPtEmbVariable p z) hn (aux310 fun s => by rw [invFun_ptEmb_eq]; exact hk s) fun _ => t
  rw [sum_mem_mapPt_eq_sum_ptEmb, Finset.sum_const, Finset.card_univ, card_onePoint_zMod_eq_add_one, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem field_eq_gt_smul {n n' : M.F} (hn : RFiltration.Opposite n n') (hk : ∀ s, RFiltration.Pred64 n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    field19 (fun s => z s ⊞₂ t • n) v = field19 z v ⊞₂ ((p + 1) * t) • n := by
  have := frobLimit_eq_gt_smul p (mapPtEmbDef p K) (invFunPtEmbVariable p z) v hn (aux310 fun s => by rw [invFun_ptEmb_eq]; exact hk s) fun _ => t
  rw [sum_mem_mapPt_eq_sum_ptEmb, Finset.sum_const, Finset.card_univ, card_onePoint_zMod_eq_add_one, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem eq_gt_smul_eq2 (γ : GL (Fin 2) (ZMod p)) : fn233 (fun s => z (γ • s)) = fn233 z := by
  classical
  have h := ((mapPtEmbEq z).inner__eq_inner__and_integralStep_eq (mapPtEmbEq z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [inner__eq_nrm_pow2, inner__eq_nrm_pow2, ← mapPt_eq_gt_smul, nrm_mapPt_eq2, nrm_mapPt_eq2] at h
  exact (pow_left_inj₀ (zero_le_nrm _) (zero_le_nrm _) two_ne_zero).1 h
theorem eq_gt_eq13 (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) :
    fn233 (fun s => FinSystem.fn101 φ hφ (z s)) = fn233 z := by
  rw [fn233, ← mapPt_eq_field, mapPt_eq_gt_eq, DefEqEq.eq443, nrm_eq_nrm16, mapPt_eq_field, fn233]

omit [Infinite K] in
theorem unit_eq6 (c : OppositePair M) {y : M.F} (h : RFiltration.Pred64 c.z c.z' y) : c.eq54.unit2 y = y :=
  RFiltration.ext (funext fun t => c.unit_eq7 (h t))
omit [Infinite K] in
theorem eq_and_eq8 (c : OppositePair M) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) :
    ∃ c' : OppositePair N, c'.z = FinSystem.fn101 φ hφ c.z ∧ c'.z' = FinSystem.fn101 φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (opposite10 φ hφ).2 c.opposite2, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem unit_eq_unit20 (c : OppositePair M) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (c' : OppositePair N)
    (hz : c'.z = FinSystem.fn101 φ hφ c.z) (hz' : c'.z' = FinSystem.fn101 φ hφ c.z') (y : M.F) :
    FinSystem.fn101 φ hφ (c.eq54.unit2 y) = c'.eq54.unit2 (FinSystem.fn101 φ hφ y) := by
  have fn274 : (DefEqEq.fn274 (Struct34.one_one K) y).hom φ hφ = DefEqEq.fn274 _ (FinSystem.fn101 φ hφ y) :=
    DefEqEq.eq454 _ _ fun s => by rw [DefEqEq.eq443, DefEqEq.eq556, DefEqEq.eq556]
  rw [← DefEqEq.eq_unit8 (Λ := Struct34.one_one K) 0 OnePoint.infty c, ← DefEqEq.eq_unit8 (Λ := Struct34.one_one K) 0 OnePoint.infty c',
    ← fn274, DefEqEq.eq541 _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : OppositePair M)
theorem mapPt_eq_gt_smul_ptEmb_eq_mapPt (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (mapPtEmbEq fun s => z (γ • s)).fn275 j (ptEmb p u) c = (mapPtEmbEq z).fn275 j (ptEmb p (γ • u)) c := by
  classical
  rw [mapPt_eq_gt_smul, DefEqEq.eq531, ptEmb_eq_smul_eq]
theorem mapPt_eq_mapPt_eq (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
    (c' : OppositePair N) (hz : c'.z = FinSystem.fn101 φ hφ c.z) (hz' : c'.z' = FinSystem.fn101 φ hφ c.z') :
    FinSystem.fn101 φ hφ ((mapPtEmbEq z).fn275 j s c) = (mapPtEmbEq fun s => FinSystem.fn101 φ hφ (z s)).fn275 j s c' := by
  rw [mapPt_eq_gt_eq, DefEqEq.eq541 _ _ _ c φ hφ c' hz hz']
theorem mapPt_lawOn_eq_field : ((mapPtEmbEq z).fn275 j s c).lawOn = (field19 z OnePoint.infty).lawOn := by
  rw [DefEqEq.lawOn_eq_lawOn8, ← mapPt_eq_field, DefEqEq.lawOn_eq_lawOn9]
theorem nrm_mapPt_eq : nrm ((mapPtEmbEq z).fn275 j s c) = fn233 z := by rw [DefEqEq.nrm_eq_nrm11, nrm_mapPt_eq2]
variable {c}
omit [Algebra (ZMod p) K] in
theorem inner__le_inner_8 (ξ : CurveReduction p M) {y : M.F} (hy : RFiltration.Pred64 c.z c.z' y) :
    inner_ ξ (DefEqEq.fn274 _ y) ≤ inner_ (ξ.fn275 j s c) y := by
  have := ξ.inner__le_inner_7 (DefEqEq.fn274 _ y) j s c
  rwa [DefEqEq.eq_unit8, unit_eq6 c hy] at this
theorem sum_inner__le_inner__mapPt {y : M.F} (hy : RFiltration.Pred64 c.z c.z' y) : ∑ s, inner_ (z s) y ≤ inner_ ((mapPtEmbEq z).fn275 j s c) y :=
  (sum_inner__le_inner_2 z y).trans (inner__le_inner_8 j s _ hy)
variable {z} {n n' : M.F}
theorem inner__mapPt_eq_sum (hn : RFiltration.Opposite n n') (hk : ∀ s, RFiltration.Pred64 n n' (z s)) (h₁ : RFiltration.Pred64 c.z c.z' n)
    (h₂ : RFiltration.Pred64 c.z c.z' n') : inner_ ((mapPtEmbEq z).fn275 j s c) n = ∑ s, inner_ (z s) n ∧
      inner_ (mapPtEmbEq z) (DefEqEq.fn274 _ n) = ∑ s, inner_ (z s) n ∧ Struct39 n n' ((mapPtEmbEq z).fn275 j s c) := by
  have sum : ∑ s, inner_ (z s) n + ∑ s, inner_ (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.eq_pred_iff _).1 (hk s)
  have := hn.inner__inner__le ((mapPtEmbEq z).fn275 j s c)
  have := sum_inner__le_inner_2 z n
  have := inner__le_inner_8 j s (mapPtEmbEq z) h₁
  have := sum_inner__le_inner__mapPt z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Struct39]; linarith
theorem mapPt_eq_gt_smul_add_one_mul (hn : RFiltration.Opposite n n') (hk : ∀ s, RFiltration.Pred64 n n' (z s)) (h₁ : RFiltration.Pred64 c.z c.z' n)
    (h₂ : RFiltration.Pred64 c.z c.z' n') (t : ℝ≥0) :
    (mapPtEmbEq fun s => z s ⊞₂ t • n).fn275 j s c ⊞₂ ((p + 1) * t) • n' = (mapPtEmbEq z).fn275 j s c := by
  obtain ⟨e₁, e₂, par⟩ := inner__mapPt_eq_sum j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have aux25 : RFiltration.Pred64 c.z c.z' (r • n) := (c.opposite2.eq_pred_iff _).2 (Struct39.smul ((c.opposite2.eq_pred_iff _).1 h₁) r)
  have fn274 : (DefEqEq.fn274 (Struct34.frobIter K p) (r • n)).fn275 j s c = r • n := by rw [DefEqEq.eq_unit8, unit_eq6 c aux25]
  have box : DefEqEq.fn275 (mapPtEmbEq z ⊞₂ DefEqEq.fn274 _ (r • n)) j s c =
      (mapPtEmbEq z).fn275 j s c ⊞₂ (DefEqEq.fn274 (Struct34.frobIter K p) (r • n)).fn275 j s c := by
    refine RFiltration.pushforward_eq_pushforward _ _ _ _ _ ?_
    change inner_ ((mapPtEmbEq z).fn275 j s c) ((DefEqEq.fn274 (Struct34.frobIter K p) (r • n)).fn275 j s c) = _
    rw [fn274, DefEqEq.smul_eq_smul35, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, e₁, e₂]
  rw [mapPt_eq_gt_smul_eq_mapPt_add z hn hk, box, fn274]
  exact Struct39.aux340 (smul_zero2 hn r) (par.smul8 r)

end NSInvEqAnd
end CoreLib.ModP

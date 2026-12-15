module

public import Arithmetic.CoreLib.ModP.SmulMemSpanAbs

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace CoreLib.ModP.NSAlg
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def MemAlgAbbrev (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ Alg s
abbrev fn274 (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def mk0GenPtPow (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (genPt c ^ n) (pow_ne_zero n (genPt_ne_zero c))
def mk0PowPow_ne_zero (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure Pred10 {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, MemAlgAbbrev (b v : OnePoint K) r ∧ g = fn274 (κ v) * invZeroDet_fin_two (mk0GenPtPow (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → MemAlgAbbrev (s : OnePoint K) g
  infty : ∃ r, MemAlgAbbrev OnePoint.infty r ∧ g = r * invZeroDet_fin_two (mk0PowPow_ne_zero K G)

structure Struct41 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends ImpEndImp K W m where
  idem : ∀ i, π i * π i = π i
  neImpImp : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  addMulEqMul : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  oneEqOneBaseChangeRatFunc : ∀ g, (ϱ (fn274 g)).1 = (ρ g).1.baseChange (RatFunc K)
  oneZeroOneEqSumMem : ∀ β, (ϱ (oneZeroOneDet_fin_twoDef β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  ratFuncInvZeroOne : ∀ t : (RatFunc K)ˣ, (ϱ (invZeroDet_fin_two t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  memAlgImpPred : ∀ s g, MemAlgAbbrev s g → ∀ S, toImpEndImp.Pred S → ∀ w ∈ spanAbsExists s S, (ϱ g).1 w ∈ spanAbsExists s S
  specialLinearGroupFinRatFunc : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, Eq15 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, ExistsMemSpanAbs c w x → ExistsMemSpanAbs c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace Struct41
variable (R : Struct41 K W m)
abbrev baseChangeRatFuncTheorem (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem mul_one_eq_one2 (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem pred_top : R.toImpEndImp.Pred ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem baseChange_eq_baseChange_zero (i j : ℤ) (w) : R.baseChangeRatFuncTheorem i (R.baseChangeRatFuncTheorem j w) = if i = j then R.baseChangeRatFuncTheorem j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.neImpImp i j h]

theorem invZero_one_eq_ratFunc (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.baseChangeRatFuncTheorem i w = w) :
    (R.ϱ (invZeroDet_fin_two t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.ratFuncInvZeroOne, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.baseChange_eq_baseChange_zero, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, baseChangeRatFuncTheorem, R.out i hi]; simp
    simp

variable {R}
theorem one_mem2 {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toImpEndImp.Pred (z a)) {g}
    (hg : MemAlgAbbrev (c : OnePoint K) g) {w} (hw : w ∈ fn83 c z) : (R.ϱ g).1 w ∈ fn83 c z :=
  mem25 _ _ (fun a _ hr _ hx => genPt_pow_sub_smul a (R.memAlgImpPred _ g hg _ (hz a) _ (tensor_mem_spanAbs hr hx))) hw

theorem mul_invZero_mkGen_one {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ fn83 c z) :
    (R.ϱ (fn274 κ * invZeroDet_fin_two (mk0GenPtPow c n))).1 w ∈ fn83 c z' := by
  refine mem25 _ _ (fun a r hr x hx => ?_) hw
  rw [R.mul_one_eq_one2, R.ratFuncInvZeroOne, R.oneEqOneBaseChangeRatFunc, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : genPt c ^ (-a) * ((mk0GenPtPow c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      genPt c ^ (-(a + n * (2 * i + 1))) := by
    rw [mk0GenPtPow, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (genPt_ne_zero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact genPt_pow_sub_smul_tensor_mem _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem struct_add_mul_add (hg : Pred10 b κ n G g) (hs : ∀ v a, R.toImpEndImp.Pred (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : Struct38 b z c w) (hi : R.baseChangeRatFuncTheorem i w = w) : Struct38 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.memAlgImpPred _ g (hg.off s h) _ R.pred_top _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.mul_one_eq_one2]
    exact mul_invZero_mkGen_one (hz v) (one_mem2 (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((mk0PowPow_ne_zero K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [mk0PowPow_ne_zero, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.mul_one_eq_one2, R.invZero_one_eq_ratFunc _ hi, ← map_smul, smul_smul, e]
    exact R.memAlgImpPred _ r hr _ R.pred_top _ hw.infty

variable (R b z) in
def spanRatFuncAbs (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, Struct38 b z (c - G * (2 * i + 1)) w ∧ R.baseChangeRatFuncTheorem i w = w}

theorem baseChange_mem_spanRat_add (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.baseChangeRatFuncTheorem i w ∈ R.spanRatFuncAbs b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.spanRatFuncAbs b z G _).comap (R.baseChangeRatFuncTheorem i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.baseChange_eq_baseChange_zero, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact Struct38.struct_baseChange_ratFunc hw _ fun v a => hπ v a i

theorem invZero_mul_oneZero_one (hs : ∀ v a, R.toImpEndImp.Pred (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.spanRatFuncAbs b z G c) : (R.ϱ (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β)).1 w ∈ R.spanRatFuncAbs b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.spanRatFuncAbs b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.spanRatFuncAbs b z G c := by
    refine (Submodule.span_le (p := (R.spanRatFuncAbs b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.struct_baseChange_ratFunc _ fun v a => (hs v a l).2).aux139 ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.addMulEqMul, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.spanRatFuncAbs b z G c, (R.ϱ (invZeroDet_fin_two t)).1 w ∈ R.spanRatFuncAbs b z G c := by
    refine (Submodule.span_le (p := (R.spanRatFuncAbs b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.invZero_one_eq_ratFunc t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.mul_one_eq_one2, R.oneZeroOneEqSumMem, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem mul_invZero_mul_oneZero (hg : Pred10 b κ n G g) (hs : ∀ v a, R.toImpEndImp.Pred (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β))).1 (R.baseChangeRatFuncTheorem i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.mul_one_eq_one2]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (invZero_mul_oneZero_one hs t β (baseChange_mem_spanRat_add (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := struct_add_mul_add hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end Struct41

end CoreLib.ModP.NSAlg

module

public import Arithmetic.CoreLib.ModP.OneZeroOneDetFinTwoDef
import Arithmetic.CoreLib.ModP.MemIffElimIntDegree
import Arithmetic.CoreLib.ModP.SumMemRangePowTensor

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure ImpEndImp (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  oneZeroOneEq2 : ∀ α, (ρ (oneZeroOne α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  oneZeroOneEq : ∀ β, (ρ (oneZeroOneDet_fin_twoDef β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  invZeroOneEq : ∀ t : Kˣ, (ρ (invZeroDet_fin_two t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def Eq15 (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def spanAbsExists (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, Eq15 s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def ExistsMemSpanAbs (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ spanAbsExists (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem iff_mem {s : OnePoint K} {r : RatFunc K} : Eq15 s r ↔ r ∈ NSAlgHomEq.fn74 s := NSAlgHomEq.mem_iff_elim_intDegree.symm
private theorem tensor_mem_spanAbs {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ NSAlgHomEq.fn74 s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ spanAbsExists s S := Submodule.subset_span ⟨r, x, iff_mem.2 hr, hx, rfl⟩
private theorem ratFunc_mem {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ spanAbsExists s S) : NSAlgHomEq.fn249 (RatFunc K) f w ∈ NSAlgHomEq.fn74 s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [NSAlgHomEq.tensor_eq_smul]
    exact NSAlgHomEq.smul_mem3 _ (iff_mem.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact NSAlgHomEq.smul_mem3 _ ha
theorem ExistsMemSpanAbs.eq301 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : ExistsMemSpanAbs c w x) (h' : ExistsMemSpanAbs c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (NSAlgHomEq.fn249 (RatFunc K) f) e
  simp only [map_add, map_smul, NSAlgHomEq.tensor_eq_smul, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine NSAlgHomEq.eq_zero56 (c := c) (sub_mem (ratFunc_mem f hu') (ratFunc_mem f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def ImpEndImp.Pred {n : ℕ} (R : ImpEndImp K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem smul_baseChange_ratFunc_mem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ NSAlgHomEq.fn74 s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ spanAbsExists s S) :
    r • T.baseChange (RatFunc K) w ∈ spanAbsExists s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact tensor_mem_spanAbs (mul_mem hr (iff_mem.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem sum_mem_range_pow_smul_baseChange_ratFunc {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ NSAlgHomEq.fn74 s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ spanAbsExists s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ spanAbsExists s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => smul_baseChange_ratFunc_mem (pow_mem hr l) (hT l) hw
private theorem ExistsMemSpanAbs.trivObj (c : K) : ExistsMemSpanAbs c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem ExistsMemSpanAbs.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : ExistsMemSpanAbs c w x) (h' : ExistsMemSpanAbs c w' x') :
    ExistsMemSpanAbs c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem ExistsMemSpanAbs.existsMem_one_smul_baseChange {c : K} (r : NSAlgHomEq.fn74 (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : ExistsMemSpanAbs c w x) :
    ExistsMemSpanAbs c (r.1 • T.baseChange (RatFunc K) w) (NSAlgHomEq.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := NSAlgHomEq.one_eq_add_sub r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (tensor_mem_spanAbs hr' trivial) (smul_baseChange_ratFunc_mem r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (NSAlgHomEq.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem ExistsMemSpanAbs.field136 {c : K} (r : NSAlgHomEq.fn74 (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : ExistsMemSpanAbs c w x) :
    ExistsMemSpanAbs c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, NSAlgHomEq.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using ExistsMemSpanAbs.trivObj c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.existsMem_one_smul_baseChange (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem aux322 {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (oneZeroOne a)) (hu : ∀ a, p (oneZeroOneDet_fin_twoDef a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : oneZeroOne (0 : A) = 1 := by simpa using NSAlgHomEq.oneZero_add_eq_oneZero_mul_oneZero (0 : A) 0
  have h₀' : oneZeroOneDet_fin_twoDef (0 : A) = 1 := by simpa using NSAlgHomEq.oneZero_add_eq_oneZero (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (oneZeroOne (A := A)) ∪ Set.range oneZeroOneDet_fin_twoDef) := by
    rw [closure_range_oneZero_eq]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := oneZeroOne (-a)) (by rw [← NSAlgHomEq.oneZero_add_eq_oneZero_mul_oneZero, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := oneZeroOneDet_fin_twoDef (-a)) (by rw [← NSAlgHomEq.oneZero_add_eq_oneZero, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem aux345 {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, Eq15 s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (NSAlgHomEq.fn74 s), SpecialLinearGroup.map (NSAlgHomEq.fn74 s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, iff_mem.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (NSAlgHomEq.fn74 s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def ImpEndImp.rep {n : ℕ} (R : ImpEndImp K W n) : NSAlgHomEq.Struct41 K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (oneZeroOne a), fun a b => by rw [NSAlgHomEq.oneZero_add_eq_oneZero_mul_oneZero, map_mul], R.oneZeroOneEq2⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (oneZeroOneDet_fin_twoDef a), fun a b => by rw [NSAlgHomEq.oneZero_add_eq_oneZero, map_mul], R.oneZeroOneEq⟩
  eqOneZero2 _ := rfl
  eqOneZero3 _ := rfl
private theorem ImpEndImp.mul_end_tensor_specialLinearGroup [Infinite K] {n : ℕ} (R : ImpEndImp K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (oneZeroOne α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (oneZeroOneDet_fin_twoDef β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (invZeroDet_fin_two t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, fn94, hd, hc⟩ := R.rep.of_exists7 F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have h6 : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [h6, hc, NSAlgHomEq.const_eq_one_eq, hΘ, one_smul]; rfl
  · rw [h6, hu, NSAlgHomEq.ImpAddEq.twistBy_one_eq_sumMem, NSAlgHomEq.ImpAddEq.sumMemRangePowTensor, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h6, fn94, NSAlgHomEq.ImpAddEq.twistBy_one_eq_sumMem, NSAlgHomEq.ImpAddEq.sumMemRangePowTensor, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h6, hd, R.rep.one_eq_sum_mem _ (fun i => -2 * i - 1) R.π R.invZeroOneEq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem ImpEndImp.of_exists7 [Infinite K] {n : ℕ} (R : ImpEndImp K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (oneZeroOneDet_fin_twoDef β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (invZeroDet_fin_two t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, Eq15 s (g i j)) → ∀ S, R.Pred S →
        ∀ w ∈ spanAbsExists s S, (ϱ g).1 w ∈ spanAbsExists s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, Eq15 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, ExistsMemSpanAbs c w x → ExistsMemSpanAbs c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, fn94, hd⟩ := R.mul_end_tensor_specialLinearGroup (RatFunc K)
  refine ⟨ϱ, hc, fn94, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := aux345 g hg
    clear hg
    induction g using aux322 with
    | hl a =>
      intro w hw
      rw [NSAlgHomEq.map_oneZero_eq_oneZero, hu]
      exact sum_mem_range_pow_smul_baseChange_ratFunc a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [NSAlgHomEq.map_oneZero_eq_oneZero2, fn94]
      exact sum_mem_range_pow_smul_baseChange_ratFunc a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := aux345 g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (NSAlgHomEq.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using aux322 with
    | hl a =>
      intro w x hw
      rw [NSAlgHomEq.map_oneZero_eq_oneZero, NSAlgHomEq.map_oneZero_eq_oneZero, hu, R.oneZeroOneEq2]
      exact hw.field136 a _ _
    | hu a =>
      intro w x hw
      rw [NSAlgHomEq.map_oneZero_eq_oneZero2, NSAlgHomEq.map_oneZero_eq_oneZero2, fn94, R.oneZeroOneEq]
      exact hw.field136 a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end CoreLib.ModP

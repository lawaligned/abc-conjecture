module

public import Arithmetic.CoreLib.JetTheory.ProdMulRealAbsZero
import Arithmetic.CoreLib.JetTheory.AlongEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FinSystem.{0} (Fpbar p)} {c : ℕ}

def MonOneAddDiv (p : ℕ) (j s : B → ℕ) : Type := {I : Jet.Mon (oneAddOne j) // ∀ β, Jet.pdeg p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (MonOneAddDiv p j s) := (mon_abs_pdeg_finite p (Fact.out : p.Prime).pos j s).fintype
def field28 {s : B → ℕ} (ξ : Jet.WittPt p B (Fpbar p)) (x : MonOneAddDiv p j s → M.toLatticeSystem.W) : M.toLatticeSystem.W :=
  ∑ I, Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem eq_zero106 {V : Type} [AddCommGroup V] [Module (Fpbar p) V] (x : Jet.Mon (oneAddOne j) →₀ V)
    (h : ∀ ξ : Jet.WittPt p B (Fpbar p), (x.sum fun I v => Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := NSAlong.eq246 (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem mem_span_fpbar_range {V : Type} [AddCommGroup V] [Module (Fpbar p) V] (x : Jet.Mon (oneAddOne j) →₀ V) (J : Jet.Mon (oneAddOne j)) :
    x J ∈ Submodule.span (Fpbar p) (Set.range fun ξ : Jet.WittPt p B (Fpbar p) =>
      x.sum fun I v => Jet.ev (Fpbar p) (oneAddOne j) ξ (MvPolynomial.monomial I 1) • v) :=
  NSAlong.mem29 (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : MonOneAddDiv p j s → M.toLatticeSystem.W) : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.W := ∑ I, Finsupp.single I.1 (x I)
private theorem ext_eq_field {s : B → ℕ} (ξ : Jet.WittPt p B (Fpbar p)) (x : MonOneAddDiv p j s → M.toLatticeSystem.W) : NSAlong.fn255 ξ (ext x) = field28 ξ x := by
  simp only [ext, field28, map_sum, NSAlong.single_eq_eqEq_smul]
private theorem ext_one_eq {s : B → ℕ} (x : MonOneAddDiv p j s → M.toLatticeSystem.W) (I : MonOneAddDiv p j s) : ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem ext_eq_zero {s : B → ℕ} (x : MonOneAddDiv p j s → M.toLatticeSystem.W) {I : Jet.Mon (oneAddOne j)}
    (hI : ¬ ∀ β, Jet.pdeg p I β ≤ s β) : ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem eq_zero83 {s : B → ℕ} {x : MonOneAddDiv p j s → M.toLatticeSystem.W} (h : ∀ ξ : Jet.WittPt p B (Fpbar p), field28 ξ x = 0) : x = 0 := by
  have h0 : ext x = 0 := eq_zero106 _ fun ξ => (ext_eq_field ξ x).trans (h ξ)
  funext I
  rw [← ext_one_eq x I, h0]
  rfl
open Classical in
def Zero3.fn179 (w : Zero3 M j c) (s d : B → ℕ) : Matrix (MonOneAddDiv p j s) (MonOneAddDiv p j s) M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  Matrix.diagonal fun I => w.G.prOf {h | ∀ β, h β * p ^ j β + s β = d β + Jet.pdeg p I.1 β}

structure SubEqGt (w : Zero3 M j c) (s : B → ℕ) where
  𝕄 : M.Sub (MonOneAddDiv p j fun β => s β + c * p ^ j β)
  τ : Jet.Mon (oneAddOne j) →₀ Matrix (MonOneAddDiv p j fun β => s β + c * p ^ j β) (MonOneAddDiv p j fun β => s β + c * p ^ j β) M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  base : ∀ x, (∀ I, ¬ (∀ β, Jet.pdeg p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  fn26 : ∀ J, 𝕄.oneMapEqGt (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, eqGtSumOneComp (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : Jet.WittPt p B (Fpbar p),
    field28 ξ (τ.sum fun J t => Jet.ev (Fpbar p) (oneAddOne j) ε (MvPolynomial.monomial J 1) • eqGtSumOneComp t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (field28 (ξ + ε) x)
  field17 : ∀ d, 𝕄.oneMapEqGt (w.fn179 _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, eqGtSumOneComp (τ J) (eqGtSumOneComp (w.fn179 _ d) x) = eqGtSumOneComp (w.fn179 _ (d + Jet.pdeg p J)) (eqGtSumOneComp (τ J) x)

section Proof
open NSAlong
variable (w : Zero3 M j c) {b : B → ℕ}

private theorem eqGt_diagonal_eq_one {_ : DecidableEq (MonOneAddDiv p j b)} (f : MonOneAddDiv p j b → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (x : MonOneAddDiv p j b → M.toLatticeSystem.W)
    (I : MonOneAddDiv p j b) : eqGtSumOneComp (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [eqGt_eq_sum_one, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem eqGt_eq_prOf_abs2 (d : B → ℕ) (x : MonOneAddDiv p j b → M.toLatticeSystem.W) (I : MonOneAddDiv p j b) : eqGtSumOneComp (w.fn179 b d) x I =
    (w.G.prOf {h | ∀ β, h β * p ^ j β + b β = d β + Jet.pdeg p I.1 β}).1 (x I) := by
  rw [Zero3.fn179, eqGt_diagonal_eq_one]

private def eqEq17 (x : MonOneAddDiv p j b → M.toLatticeSystem.W) :
    Matrix (MonOneAddDiv p j b) (MonOneAddDiv p j b) M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' →ₗ[Fpbar p] (MonOneAddDiv p j b → M.toLatticeSystem.W) where
  toFun t := eqGtSumOneComp t x
  map_add' t t' := by
    funext I
    simp [eqGt_eq_sum_one, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [eqGt_eq_sum_one, Finset.smul_sum]

variable (b) in
open Classical in
private def fn119 : Jet.Mon (oneAddOne j) →₀ Matrix (MonOneAddDiv p j b) (MonOneAddDiv p j b) M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : MonOneAddDiv p j b => (along w I.1).support)
    (fun J => Matrix.of fun I' I => along w I.1 J I'.1) fun J h => by
      by_contra tendstoAtTop
      refine h (Matrix.ext fun I' I => ?_)
      have : along w I.1 J = 0 := by
        by_contra h6
        exact tendstoAtTop (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 h6⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem eq_along_one (J : Jet.Mon (oneAddOne j)) (I' I : MonOneAddDiv p j b) : fn119 w b J I' I = along w I.1 J I'.1 := rfl

private def fn284 (ε : Jet.WittPt p B (Fpbar p)) : Module.End (Fpbar p) (MonOneAddDiv p j b → M.toLatticeSystem.W) := eqGtSumOneComp (fn255 ε (fn119 w b))

private theorem eq_sum_eq_gt_fpbar_oneAdd_monomial (ε : Jet.WittPt p B (Fpbar p)) (x : MonOneAddDiv p j b → M.toLatticeSystem.W) : fn284 w ε x =
    (fn119 w b).sum fun J t => Jet.ev (Fpbar p) (oneAddOne j) ε (MvPolynomial.monomial J 1) • eqGtSumOneComp t x := by
  change eqEq17 x (fn255 ε (fn119 w b)) = _
  rw [eq_sum_eq_gt_eqEq_smul, map_finsuppSum]
  simp only [map_smul]
  rfl

private def applyₗCompToLinearMap (v : M.toLatticeSystem.W) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' →ₗ[Fpbar p] M.toLatticeSystem.W :=
  LinearMap.applyₗ v ∘ₗ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'.val.toLinearMap

private def eq58 (ε : Jet.WittPt p B (Fpbar p)) (y : MonOneAddDiv p j b → M.toLatticeSystem.W) : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.W :=
  ∑ I, Finsupp.mapRange (applyₗCompToLinearMap (y I)) (map_zero _) (fn255 ε (along w I.1))

private theorem eq_sum_along_one (ε : Jet.WittPt p B (Fpbar p)) (y : MonOneAddDiv p j b → M.toLatticeSystem.W) (I' : Jet.Mon (oneAddOne j)) :
    eq58 w ε y I' = ∑ I, (fn255 ε (along w I.1) I').1 (y I) := by
  rw [eq58, Finsupp.finsetSum_apply]
  rfl

private theorem eq_inv_mul_add (ξ ε : Jet.WittPt p B (Fpbar p)) (y : MonOneAddDiv p j b → M.toLatticeSystem.W) :
    fn255 ξ (eq58 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (field28 (ξ + ε) y) := by
  simp only [eq58, field28, map_sum, ← eq_mapRange_map_zero, along_eq_eqEq_add, map_smul]
  rfl

private theorem eq_one14 (ε : Jet.WittPt p B (Fpbar p)) (y : MonOneAddDiv p j b → M.toLatticeSystem.W) (I' : MonOneAddDiv p j b) :
    fn284 w ε y I' = eq58 w ε y I'.1 := by
  rw [eq_sum_along_one, fn284, eqGt_eq_sum_one]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (Fpbar p) M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' I' I (fn255 ε (fn119 w b)) =
      Finsupp.lapply (R := Fpbar p) I'.1 (fn255 ε (along w I.1)) := by
    rw [eq_mapRange_map_zero, eq_mapRange_map_zero]
    exact congrArg (fn255 ε) (Finsupp.ext fun J => eq_along_one w J I' I)
  exact congrArg (fun a : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' => a.1 (y I)) e

private theorem eq462 {ε : Jet.WittPt p B (Fpbar p)} {y z : MonOneAddDiv p j b → M.toLatticeSystem.W}
    (h : ∀ ξ, field28 ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (field28 (ξ + ε) y)) : fn284 w ε y = z := by
  have e : eq58 w ε y = ext z := eq246 (p := p) fun ξ => by rw [eq_inv_mul_add, ext_eq_field, h]
  funext I'
  rw [eq_one14, e, ext_one_eq]

private theorem zero_eq12 (y : MonOneAddDiv p j b → M.toLatticeSystem.W) : fn284 w 0 y = y :=
  eq462 w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem eqGt_zero_eq2 (y : MonOneAddDiv p j b → M.toLatticeSystem.W) : eqGtSumOneComp (fn119 w b 0) y = y := by
  rw [← zero_wittPt_eq_zero (p := p) (K := Fpbar p) (fn119 w b)]
  exact zero_eq12 w y

private theorem field_add_eq_field_add_field (ξ : Jet.WittPt p B (Fpbar p)) (x y : MonOneAddDiv p j b → M.toLatticeSystem.W) : field28 ξ (x + y) = field28 ξ x + field28 ξ y := by
  simp only [field28, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem field_smul_eq_smul (ξ : Jet.WittPt p B (Fpbar p)) (r : Fpbar p) (x : MonOneAddDiv p j b → M.toLatticeSystem.W) :
    field28 ξ (r • x) = r • field28 ξ x := by
  simp only [field28, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
private def fn218 : Submodule (Fpbar p) (MonOneAddDiv p j b → M.toLatticeSystem.W) where
  carrier := {y | ∀ ξ ε, field28 ξ (fn284 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (field28 (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, field_add_eq_field_add_field, field_add_eq_field_add_field, map_add, hx, hy]
  zero_mem' ξ ε := by simp [field28]
  smul_mem' r x hx ξ ε := by rw [map_smul, field_smul_eq_smul, field_smul_eq_smul, map_smul, hx]

private theorem eq_add8 {y : MonOneAddDiv p j b → M.toLatticeSystem.W} (hy : y ∈ fn218 w b) (ε ε' : Jet.WittPt p B (Fpbar p)) :
    fn284 w ε' (fn284 w ε y) = fn284 w (ε' + ε) y := by
  refine eq462 w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem mem32 {y : MonOneAddDiv p j b → M.toLatticeSystem.W} (hy : y ∈ fn218 w b) (ε : Jet.WittPt p B (Fpbar p)) :
    fn284 w ε y ∈ fn218 w b := fun ξ ε' => by
  rw [eq_add8 w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem eqGt_mem2 {N : Submodule (Fpbar p) (MonOneAddDiv p j b → M.toLatticeSystem.W)} {y : MonOneAddDiv p j b → M.toLatticeSystem.W}
    (h : ∀ ε, fn284 w ε y ∈ N) (J : Jet.Mon (oneAddOne j)) : eqGtSumOneComp (fn119 w b J) y ∈ N := mem29 (p := p) (eqEq17 y) h J

private theorem mem50 {N : Submodule (Fpbar p) (MonOneAddDiv p j b → M.toLatticeSystem.W)} {y : MonOneAddDiv p j b → M.toLatticeSystem.W}
    (h : ∀ J, eqGtSumOneComp (fn119 w b J) y ∈ N) (ε : Jet.WittPt p B (Fpbar p)) : fn284 w ε y ∈ N := mem49 (eqEq17 y) h ε

private theorem mem48 {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : MonOneAddDiv p j b → M.toLatticeSystem.W}
    (hy : ∀ I, ¬ (∀ β, Jet.pdeg p I.1 β ≤ s β) → y I = 0) : y ∈ fn218 w b := fun ξ ε => by
  rw [← eq_inv_mul_add, ← ext_eq_field]
  congr 1
  ext I'
  by_cases hI' : ∀ β, Jet.pdeg p I' β ≤ b β
  · exact (ext_one_eq _ ⟨I', hI'⟩).trans (eq_one14 w ε y ⟨I', hI'⟩)
  rw [ext_eq_zero _ hI', eq_sum_along_one]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, Jet.pdeg p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : Jet.pdeg p I.1 β + c * p ^ j β < Jet.pdeg p I' β := by have := hI β; have := hb β; omega
    have h0 : fn255 ε (along w I.1) I' = 0 :=
      mem49 (N := ⊥) (Finsupp.lapply (R := Fpbar p) I') (fun J => along_eq_zero w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem eqGt_eq_eqGt_eq_gt_prOf_abs (J : Jet.Mon (oneAddOne j)) (d : B → ℕ) (x : MonOneAddDiv p j b → M.toLatticeSystem.W) :
    eqGtSumOneComp (w.fn179 b d) (eqGtSumOneComp (fn119 w b J) x) = eqGtSumOneComp (fn119 w b J) fun I =>
      (w.G.prOf {h | ∀ β, h β * p ^ j β + Jet.pdeg p J β + b β = d β + Jet.pdeg p I.1 β}).1 (x I) := by
  funext I'
  rw [eqGt_eq_prOf_abs2, eqGt_eq_sum_one, eqGt_eq_sum_one, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, eq_along_one]
  refine congrArg (fun a : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' => a.1 (x I)) (mul_prOf_eq_prOf w.G fun h' h h6 => forall_congr' fun β => ?_).symm
  have := mul_pow_add_pdeg w h6 β
  omega

open Classical in
private def small (M : FinSystem.{0} (Fpbar p)) (s b : B → ℕ) : M.Sub (MonOneAddDiv p j b) :=
  Sub.oneMapEqGt (Matrix.diagonal fun I : MonOneAddDiv p j b => if ∀ β, Jet.pdeg p I.1 β ≤ s β then 1 else 0) ⊤

private theorem eq_zero_of_mem_small {s : B → ℕ} {x : MonOneAddDiv p j b → M.toLatticeSystem.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, Jet.pdeg p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [eqGt_diagonal_eq_one, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [eqGt_diagonal_eq_one]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def fn187 (s : B → ℕ) : M.Sub (MonOneAddDiv p j b) :=
  (fn119 w b).support.sup fun J => (small M s b).oneMapEqGt (fn119 w b J)

private theorem eqGt_mem_one {s : B → ℕ} {x : MonOneAddDiv p j b → M.toLatticeSystem.W} (hx : x ∈ (small M s b).1)
    (J : Jet.Mon (oneAddOne j)) : eqGtSumOneComp (fn119 w b J) x ∈ (fn187 w b s).1 := by
  by_cases tendstoAtTop : J ∈ (fn119 w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).oneMapEqGt (fn119 w b J)) tendstoAtTop ⟨x, hx, rfl⟩
  · change eqEq17 x (fn119 w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 tendstoAtTop, map_zero]
    exact zero_mem _

private theorem one_le8 {s : B → ℕ} {N : Submodule (Fpbar p) (MonOneAddDiv p j b → M.toLatticeSystem.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, eqGtSumOneComp (fn119 w b J) x ∈ N) : (fn187 w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (MonOneAddDiv p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

theorem permute_eq5 (w : Zero3 M j c) (s : B → ℕ) : Nonempty (SubEqGt w s) := by
  have h8 : ∀ x ∈ (small M s fun β => s β + c * p ^ j β).1, x ∈ fn218 w _ := fun x hx =>
    mem48 w (fun _ => le_rfl) (eq_zero_of_mem_small.1 hx)
  refine ⟨⟨fn187 w _ s, fn119 w _, fun x hx => ?_, fun J => ?_, fun x _ => eqGt_zero_eq2 w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← eqGt_zero_eq2 w x]
    exact eqGt_mem_one w (eq_zero_of_mem_small.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (one_le8 w fun x hx => eqGt_mem2 w fun ε => ?_)
    refine eqGt_mem2 w (fun ε' => ?_) J
    rw [eq_add8 w (h8 x hx)]
    exact mem50 w (eqGt_mem_one w hx) _
  · rw [← eq_sum_eq_gt_fpbar_oneAdd_monomial]
    exact one_le8 w (fun x hx => eqGt_mem2 w (mem32 w (h8 x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (one_le8 w fun x hx J => ?_)
    rw [Submodule.mem_comap, eqGt_eq_eqGt_eq_gt_prOf_abs]
    exact eqGt_mem_one w (eq_zero_of_mem_small.2 fun I hI => by rw [eq_zero_of_mem_small.1 hx I hI, map_zero]) J
  · rw [eqGt_eq_eqGt_eq_gt_prOf_abs]
    congr 1
    funext I
    rw [eqGt_eq_prOf_abs2]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end CoreLib.JetTheory.TransferProp

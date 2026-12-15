import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMapRingHomAlgFin
import Arithmetic.CoreLib.JetTheory.MapAlgHomToAlgHomAlgConstDepAdd
import Support.NSAux.NSAbsInlEq.AbsInlEqGtCoeff
import Support.NSAux.NSFn.WeightMulSubEqWeight
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Arithmetic.ExplicitBounds.NSZeroLtImp.Lemmas
section

namespace ExplicitBounds2.SubspaceTheorem2
open MvPolynomial NSAux32 NSAux32.NSAbsInlEq4 in
private theorem struct_mul_add_mul {n q c m l : ℕ} (h : NSZeroLtImp2.ZeroLtImpAddOne n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, Struct26 B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, MemSupportLe (oneEqPow p i) (l * T) (NSAux32.ev k (actOn (B' b) (NSAux32.genPt p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := ne_zero_and_sum_eq_zero (A := NSAux32.Mon n m) (C := Option (Fin q) × finMonFinImpDef p n m l c T)
    (k := k) (fun a => a.wt (addOneMulPowDef p)) (fun cc => fn162 p n m l c T cc.2) hx0 hx1
    (by rw [sum_option_fin_finMon]; simpa [totalOf] using hx)
    (fun cc a' => absInlEqGtCoeff p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => le_addOne2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * absInlEqGtCoeff p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨sumMemSupportMonomialEqEq u, ⟨sumMem_ne_zero5 hu0, sumMem_mem_supported_abs u, ?_, fun b i => pred_oneEq_add_mul (hsome b) i,
    fun b e i0 i => memSupport_field_actOn_imp (B' b) e i0 i (aux469 (hsome b) i),
    fun b e i0 => pred_oneEq_add_mul_add_mul_sum (hsome b) e i0⟩, fun b i => aux469 (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := eqEq_eq4 (sumMem_mem_supported_abs u) hd
  have h6 : ∀ i, a.wt (oneEqPow p i) ≤ (l + c) * T := fun i => by
    have := pred_oneEq_add_mul hnone i (eqEq a) (by rwa [actOn_one_matrix_eq2, genPt_eq])
    rwa [weight_eqEq_eq] at this
  rw [weight_eqEq_eq, pow_eq_sum_oneEq]
  calc ∑ i, a.wt (oneEqPow p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => h6 i
    _ = n * ((l + c) * T) := by simp

end ExplicitBounds2.SubspaceTheorem2

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_isWeightedHomogeneous {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_weightedHomogeneousComponent_eq {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := aeval_isWeightedHomogeneous hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem weightedHomogeneousComponent_support_subset (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def eqWeightedHomogeneousSubmoduleToAddSubgroup (w : σ → ℤ) : NSAux32.RFiltration (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_eqWeighted_iff_isWeightedHomogeneous {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (eqWeightedHomogeneousSubmoduleToAddSubgroup K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def powOneFin (p : ℕ) {ι : Type} {dep : ι → ℕ} : VarT dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def oneEqZeroPowOne (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : VarT dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem sumMap_eq_actOn_genPt_fin_eq_gt (m N : ℕ) (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    sumMapRingHomAlgFin p K m N fn221 = NSAux32.actOn fn221 (genPt p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [sumMapRingHomAlgFin, NSAux32.actOn, Matrix.mulVec, dotProduct, Matrix.map_apply, NSAux32.fn274, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem leCoeff_eqWeighted_powOne_dep_eq_fin_eq (m N : ℕ) (l : Fin N) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleToAddSubgroup K (powOneFin p (dep := fun _ : Fin N => m + 1))) 1 m (genPt p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [genPt, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_eqWeighted_iff_isWeightedHomogeneous, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem sumMap_one_coeff_one_isWeightedHomogeneous (m N : ℕ) (fn221 : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : VarT fun _ : Fin N => m + 1) :
    ((sumMapRingHomAlgFin p K m N fn221 v.1.1).coeff v.1.2).IsWeightedHomogeneous (powOneFin p) (powOneFin p v) := by
  have h := NSAux32.LeCoeffMemMulPow.actOn (Φ := eqWeightedHomogeneousSubmoduleToAddSubgroup K (powOneFin p)) (k := K) (fun c => isWeightedHomogeneous_C _
      c) fn221
    (fun l => leCoeff_eqWeighted_powOne_dep_eq_fin_eq m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_eqWeighted_iff_isWeightedHomogeneous, one_mul] at h
  rw [sumMap_eq_actOn_genPt_fin_eq_gt]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem leCoeff_eqWeighted_oneEq_dep (m N : ℕ) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleToAddSubgroup K (oneEqZeroPowOne p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (genPt p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [genPt, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_eqWeighted_iff_isWeightedHomogeneous, zero_mul]
  have h := isWeightedHomogeneous_X K (oneEqZeroPowOne p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [oneEqZeroPowOne] using h

omit [Fact (Nat.Prime p)] in
private theorem leCoeff_eqWeighted_oneEq_dep_eq_fin_add (m N : ℕ) (i : Fin N) :
    NSAux32.LeCoeffMemMulPow (eqWeightedHomogeneousSubmoduleToAddSubgroup K (oneEqZeroPowOne p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (genPt p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [genPt, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_eqWeighted_iff_isWeightedHomogeneous, one_mul]
  have h := isWeightedHomogeneous_X K (oneEqZeroPowOne p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [oneEqZeroPowOne, Fin.succ_ne_zero] using h

private theorem genPt_one_coeff_one (m N : ℕ) (e : Fin N → ℕ) (v : VarT fun _ : Fin N =>
    m + 1) :
    ((genPtFinAdd p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (oneEqZeroPowOne p) (powOneFin p v) := by
  have h := ((leCoeff_eqWeighted_oneEq_dep (K := K) (p := p) m N).pow (e v.1.1)).mul (leCoeff_eqWeighted_oneEq_dep_eq_fin_add m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_eqWeighted_iff_isWeightedHomogeneous, mul_zero, zero_add, one_mul] at h
  exact h

private theorem sumMap_weightedHomogeneousComponent_powOne_eq (m N : ℕ) (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : Alg K fun _ : Fin N => m + 1) :
    ev K _ (sumMapRingHomAlgFin p K m N fn221) (weightedHomogeneousComponent (powOneFin p) n R) =
      weightedHomogeneousComponent (powOneFin p) n (ev K _ (sumMapRingHomAlgFin p K m N fn221) R) :=
  aeval_weightedHomogeneousComponent_eq (sumMap_one_coeff_one_isWeightedHomogeneous m N fn221) n R

private theorem genPt_weightedHomogeneousComponent_powOne_eq (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : Alg K fun _ : Fin N => m
    + 1) :
    ev K _ (genPtFinAdd p K m N e) (weightedHomogeneousComponent (powOneFin p) n R) =
      weightedHomogeneousComponent (oneEqZeroPowOne p) n (ev K _ (genPtFinAdd p K m N e) R) :=
  aeval_weightedHomogeneousComponent_eq (genPt_one_coeff_one m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem sumMap_eq_actOn_rename {S : Type} [CommRing S] [Algebra K S] (φ : (Alg K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : Alg K fun _ : Fin N => m + 1) :
    φ (ev K _ (sumMapRingHomAlgFin p K m N fn221) Q) =
      NSAux32.ev K (NSAux32.actOn fn221 z) (rename (fun v : VarT (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [eq_map_ringHom, NSStruct7.rename_eq_eq_gt_one]
  refine DFunLike.congr_fun (eq152 fun l => ?_) Q
  rw [sumMap_eq_actOn_genPt_fin_eq_gt]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (Alg K fun _ : Fin N => m + 1) →+* S)
    (NSAux32.actOn fn221 (genPt p (fun _ : Fin N => m + 1) K) l)) = _
  rw [NSAux32.map_ringHom_actOn_eq φ fn221 (genPt p (fun _ : Fin N => m + 1) K) l]
  refine NSAux32.truncate_actOn_eq_truncate fn221 (fun i => NSEq13.truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [genPt, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem pow_mul_sum_sub [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (NSAux32.V N) K}
    (hP : NSAux32.Struct26 B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      NSAux32.ev K (NSAux32.actOn (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, h6, hunit, hdvd⟩ := NSAux32.sub_pow_dvd_of_exists_rFiltration (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact h6 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have h8 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h9 : ∀ a, NSAux32.LeCoeffMemMulPow Φ 0 m (W a) := fun a j _ => by rw [h8, zero_mul]; exact h6 _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := NSAux32.NSFn6.fn68 (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (h9 u)
    (by rw [h8, hu]) (fun i => h9 _) (fun i => hunit _ (hy i)) (fun _ => NSAux32.LeCoeffMemMulPow.trivObj) hM
  have h10 : (fun i => W (NSAux32.actOn (B' b) (fun i => u ^ e i * y i) i)) =
      NSAux32.actOn (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, NSAux32.map_ringHom_actOn_eq]
    congr 2
    funext i
    simp
  rw [← h10, ← NSAux32.eq_map_ringHom φ] at key
  exact key

variable (m N) in
private def zeroSucc_posVariable : VarT fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def aevalEqGtEqZeroSucc : (Alg K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (Alg K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = zeroSucc_posVariable m N then Polynomial.X else Polynomial.C (X v)

private theorem aevalEq_eval_zeroSucc_eq (Q : Alg K fun _ : Fin (N + 1) => m + 1) : (aevalEqGtEqZeroSucc K m N Q).eval (X (zeroSucc_posVariable m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [aevalEqGtEqZeroSucc]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, aevalEqGtEqZeroSucc, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem le_zeroSucc2 {Q : Alg K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ aevalEqGtEqZeroSucc K m N Q)
    {a : Mon fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (zeroSucc_posVariable m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (zeroSucc_posVariable m N) ^ M * R.eval (X (zeroSucc_posVariable m N)) := by
    rw [← aevalEq_eval_zeroSucc_eq Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (zeroSucc_posVariable m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev FractionRingAlgFin : Type := FractionRing (Alg K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def mapAlgHomToAlgHomAlg : (Alg K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (FractionRingAlgFin K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (Alg K fun _ : Fin (N + 1) => m + 1) (FractionRingAlgFin K m
      N))).comp
    (aevalEqGtEqZeroSucc K m N)

private theorem mapAlg_eq_aevalEq_map (Q : Alg K fun _ : Fin (N + 1) => m + 1) :
    mapAlgHomToAlgHomAlg K m N Q = (aevalEqGtEqZeroSucc K m N Q).map (algebraMap _ (FractionRingAlgFin K m N)) := rfl

private theorem le_zeroSucc {Q : Alg K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ mapAlgHomToAlgHomAlg K m N Q) {a : Mon fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (zeroSucc_posVariable m N) := by
  refine le_zeroSucc2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (FractionRingAlgFin K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem mapAlg_zeroSucc_eq : mapAlgHomToAlgHomAlg K m N (X (zeroSucc_posVariable m N)) = Polynomial.X := by
  rw [mapAlg_eq_aevalEq_map, aevalEqGtEqZeroSucc, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem mapAlg_eval_zero_ne {v : VarT fun _ : Fin (N + 1) => m + 1} (fn94 : v ≠ zeroSucc_posVariable m N) :
    (mapAlgHomToAlgHomAlg K m N (X v)).eval 0 ≠ 0 := by
  rw [mapAlg_eq_aevalEq_map, aevalEqGtEqZeroSucc, aeval_X, ite_eq_right fn94, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem map_genPt_fin_add {S : Type} [CommRing S] (φ : (Alg K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (genPt p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, genPt, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem mul_sum_sub_add [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : Alg K fun _ : Fin N => m + 1}
    (hP : NSAux32.Struct26 B' m μ₁ μ₂ T (rename (fun v : VarT (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : Mon fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (genPtFinAdd p K m N e) (ev K _ (sumMapRingHomAlgFin p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (zeroSucc_posVariable m N) := by
  refine le_zeroSucc ?_ ha
  have h1 := sumMap_eq_actOn_rename ((mapAlgHomToAlgHomAlg K m N).comp (ev K _ (genPtFinAdd p K m N e)))
    (fun i => WittVector.map (mapAlgHomToAlgHomAlg K m N : (Alg K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingAlgFin K m
        N)[X]) (genPtFinAdd p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, eq_one_coeff_one]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (mapAlgHomToAlgHomAlg K m N : (Alg K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingAlgFin K
      m N)[X]) (genPtFinAdd p K m N e i)) =
      fun i => WittVector.map (mapAlgHomToAlgHomAlg K m N : (Alg K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingAlgFin K m
          N)[X]) (genPt p _ K 0) ^ e i *
        WittVector.map (mapAlgHomToAlgHomAlg K m N : (Alg K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingAlgFin K m N)[X]) (genPt
            p _ K i.succ) := by
    funext i
    simp only [genPtFinAdd, map_mul, map_pow]
  rw [h1, h2]
  refine pow_mul_sum_sub hP b he ?_ fun i => ?_
  · rw [map_genPt_fin_add]; exact mapAlg_zeroSucc_eq
  · rw [map_genPt_fin_add]
    exact mapAlg_eval_zero_ne fun h => Fin.succ_ne_zero i (congrArg (fun w : VarT (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem weight_powOne_eq (a : Mon fun _ : Fin N => m + 1) :
    Finsupp.weight (powOneFin p) a = (NSStruct7.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, powOneFin, NSStruct7.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem wdeg_one_eq_weight_powOne_div_pow (a : Mon fun _ : Fin N => m + 1) :
    wdeg p 1 a = (Finsupp.weight (powOneFin p) a : ℝ) / (p : ℝ) ^ m := by
  rw [NSStruct7.wdeg_one_eq_div, weight_powOne_eq, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem weight_pow_mapDomain_eq (a : Mon fun _ : Fin N => m + 1) :
    Finsupp.weight (NSAux32.pow5 p) (a.mapDomain fun v => v.1) = NSStruct7.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [NSStruct7.wt, Finsupp.weight_apply, NSAux32.pow5]

private theorem mapDomain_eq_gt_one {K : Type} [Field K] {R : Alg K fun _ : Fin N => m + 1}
    {a : Mon fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : VarT (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : VarT (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem factPrime67 : FactPrimeField12 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T fn221 _ hr hb hc' hm hT
  have hA := NSZeroLtImp2.zeroLt_add_one_add N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := struct_mul_add_mul hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K fn221
  obtain ⟨Q, rfl⟩ := NSStruct7.eq_eq9 hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (powOneFin p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (powOneFin p) n₀ Q, wdeg p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (powOneFin p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine mem_wtEq_dep_iff.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [wdeg_one_eq_weight_powOne_div_pow, wdeg_one_eq_weight_powOne_div_pow, ha.2]
  · have h := hP.deg _ (mapDomain_eq_gt_one ha₀)
    rw [weight_pow_mapDomain_eq] at h
    rw [NSStruct7.wdeg_one_eq_div, div_le_iff₀ hq]
    calc (NSStruct7.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [sumMap_weightedHomogeneousComponent_powOne_eq]
    refine mem_wtGE_dep_iff.2 fun a ha => ?_
    have hmem := mapDomain_eq_gt_one (weightedHomogeneousComponent_support_subset _ _ _ ha)
    rw [sumMap_eq_actOn_rename (rename fun v : VarT (fun _ : Fin N => m + 1) => v.1) (NSAux32.genPt p K)
      (fun i j hj => by simp only [NSAux32.genPt, WittVector.coeff_mk]; exact rename_X _ _) (fn221
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [NSStruct7.wdeg_indWt_eq_weight, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he x2
    rw [sumMap_weightedHomogeneousComponent_powOne_eq, genPt_weightedHomogeneousComponent_powOne_eq, restrictSupportAbsLeZeroSucc_pos, mem_restrictSupport_iff]
    intro a ha
    have ha' := weightedHomogeneousComponent_support_subset _ _ _ ha
    obtain ⟨i0, x3⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero x3) ((x2 i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (mul_sum_sub_add hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (zeroSucc_posVariable m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end ExplicitBounds2.SubspaceTheorem2

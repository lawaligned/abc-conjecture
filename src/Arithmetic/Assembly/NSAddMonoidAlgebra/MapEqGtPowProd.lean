import Arithmetic.Assembly.NSAddMonoidAlgebra.MulCoeffMul

open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp (Fpbar Eq6 fn216)
open CoreLib.JetTheory.Jet (Mon VarT Alg weightEqGt indWt)

noncomputable section
namespace Arithmetic2.Assembly.NSAddMonoidAlgebra

section Struct54
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : FinSystemZeroFpbarVarTDep p dep) (h : ℕ)

abbrev AddMonoidAlgebraCarrierEqMon : Type := AddMonoidAlgebra Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' (Mon dep)

abbrev singleZeroRingHomTheoremCarrierEq : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' →+* AddMonoidAlgebraCarrierEqMon Z := AddMonoidAlgebra.singleZeroRingHom

theorem singleZero_eq_single_zero (f : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem') :
    singleZeroRingHomTheoremCarrierEq Z f = AddMonoidAlgebra.single 0 f := rfl

def singleOneDef (β : VarT dep) : AddMonoidAlgebraCarrierEqMon Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def sumMemSupportDefSlice (β : VarT dep) : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : VarT dep) (v : ℕ) : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := Z.G.prOf {t | t β = v}

def powOneMul (p h : ℕ) (β : VarT dep) : ℕ := p ^ β.1.2 * h

def sumMemRangePowOneAdd (β : VarT dep) : AddMonoidAlgebraCarrierEqMon Z :=
  ∑ v ∈ Finset.range (powOneMul p h β + 1), (singleOneDef Z β - singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β)) ^ v *
    singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (powOneMul p h β - v) * slice Z β v)

def sumMemRange10 (β : VarT dep) : AddMonoidAlgebraCarrierEqMon Z :=
  ∑ v ∈ Finset.range (powOneMul p h β + 1), singleOneDef Z β ^ v *
    singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (powOneMul p h β - v) * slice Z β v)

def absEqGtOneAbs (F : VarT dep → AddMonoidAlgebraCarrierEqMon Z) : List (VarT dep) → AddMonoidAlgebraCarrierEqMon Z
  | [] => 1
  | β :: l => absEqGtOneAbs F l * F β

theorem eq_add_sumMem (β : VarT dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + sumMemSupportDefSlice Z β := by
  rw [Z.generator β, sumMemSupportDefSlice, Finsupp.sum]

theorem lt9 {β : VarT dep} {s : Mon dep} (hs : s ∈ (Z.r β).support) {γ : VarT dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.memSupport β s hs).1 γ hγ).2

theorem eq_zero64 {β j : VarT dep} (hj : j.1.2 ≤ β.1.2) {s : Mon dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (lt9 Z hs hjs))

theorem pow_single (β : VarT dep) (n : ℕ) : Eq11 Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : VarT dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using Eq11.pow Z.G (Z.eq71 β) n

theorem commute_pow_slice {j k : VarT dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  commute_prOf Z.G (pow_single Z k n) fun t => by simp [hjk]

theorem commute_slice (k : VarT dep) {s : Mon dep} {j : VarT dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  commute_prOf Z.G (Z.mulEqAdd k s) fun t => by simp [hsj]

theorem commute_sumMem_slice {k j : VarT dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (sumMemSupportDefSlice Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => commute_slice Z k (eq_zero64 Z hj hs) v

theorem commute_sumMem_pow (k j : VarT dep) (n : ℕ) : Commute (sumMemSupportDefSlice Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem commute_sumMem (k j : VarT dep) : Commute (sumMemSupportDefSlice Z k) (sumMemSupportDefSlice Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem commute_singleOne (β : VarT dep) (F : AddMonoidAlgebraCarrierEqMon Z) : Commute (singleOneDef Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem commute_sumMem_singleZero {j k : VarT dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (sumMemRangePowOneAdd Z h j) (singleZeroRingHomTheoremCarrierEq Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [eq_add_sumMem]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (commute_singleOne Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using commute_sumMem_pow Z j k 1) (commute_sumMem Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (commute_sumMem_pow Z k j _).symm
  · exact Commute.add_right (by simpa using (commute_pow_slice Z hjk 1 v).symm)
      (commute_sumMem_slice Z hj v).symm

theorem slice_mul_eq_mul (β : VarT dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.prOf {t | t β + 1 = v} := by
  rw [slice, prOf_mul_eq_mul Z.G (Z.eq71 β)]
  congr 2
  ext t; simp

theorem sumMem_mul_singleZero_eq_singleOne_mul_sumMem (β : VarT dep) :
    sumMemRangePowOneAdd Z h β * singleZeroRingHomTheoremCarrierEq Z (Z.ϱ (MvPolynomial.X β)) = singleOneDef Z β * sumMemRangePowOneAdd Z h β -
      (singleOneDef Z β - singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β)) ^ (powOneMul p h β + 1) *
        singleZeroRingHomTheoremCarrierEq Z (slice Z β (powOneMul p h β)) := by
  set A := singleOneDef Z β - singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β) with hA
  set T := powOneMul p h β
  have c3 : Commute (singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β)) (sumMemRangePowOneAdd Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (commute_singleOne Z β _).symm (Commute.refl _)) v
    · exact commute_sumMem_pow Z β β _
    · exact commute_sumMem_slice Z le_rfl v
  have h9 : sumMemRangePowOneAdd Z h β * singleZeroRingHomTheoremCarrierEq Z (Z.ν β) =
      A * sumMemRangePowOneAdd Z h β - A ^ (T + 1) * singleZeroRingHomTheoremCarrierEq Z (slice Z β T) := by
    simp only [sumMemRangePowOneAdd, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (T - 0) * slice Z β 0) * singleZeroRingHomTheoremCarrierEq Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, slice_mul_eq_mul]
      simp [prOf_empty_eq_zero]
    have hT : A * (A ^ T * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * singleZeroRingHomTheoremCarrierEq Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          singleZeroRingHomTheoremCarrierEq Z (Z.ν β)
        = A ^ (u + 1) * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [slice_mul_eq_mul, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [eq_add_sumMem, map_add, mul_add, h9, ← c3.eq, hA]
  noncomm_ring

theorem absEq_add_eq_absEq (F : VarT dep → AddMonoidAlgebraCarrierEqMon Z) (l₁ l₂ : List (VarT dep)) :
    absEqGtOneAbs Z F (l₁ ++ l₂) = absEqGtOneAbs Z F l₂ * absEqGtOneAbs Z F l₁ := by
  induction l₁ with
  | nil => simp [absEqGtOneAbs]
  | cons β l ih => simp [absEqGtOneAbs, ih, mul_assoc]

theorem commute_absEq (F : VarT dep → AddMonoidAlgebraCarrierEqMon Z) (x : AddMonoidAlgebraCarrierEqMon Z) (l : List (VarT dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (absEqGtOneAbs Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def mapEqGtPowProd (l : List (VarT dep)) (x : VarT dep → ℕ) : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem' :=
  (l.map fun β => Z.ν β ^ x β).prod

def mapEqGtSingleSum (l : List (VarT dep)) (x : VarT dep → ℕ) : Mon dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem commute_pow (β γ : VarT dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem mapEq_add_eq_mapEq (l : List (VarT dep)) (x y : VarT dep → ℕ) :
    mapEqGtPowProd Z l (x + y) = mapEqGtPowProd Z l x * mapEqGtPowProd Z l y := by
  induction l with
  | nil => simp [mapEqGtPowProd]
  | cons β l ih =>
    simp only [mapEqGtPowProd, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact commute_pow Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem mapEq_eq_mapEq {l₁ l₂ : List (VarT dep)} (hl : l₁.Perm l₂) (x : VarT dep → ℕ) :
    mapEqGtPowProd Z l₁ x = mapEqGtPowProd Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    commute_pow Z β γ _ _))

theorem mapEq3 (l : List (VarT dep)) (x : VarT dep → ℕ) :
    ∃ δ, Eq11 Z.G (mapEqGtPowProd Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [mapEqGtPowProd]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show Eq11 Z.G (Z.ν β ^ x β * mapEqGtPowProd Z l x) _ from
      (pow_single Z β (x β)).mul Z.G hδ⟩

theorem commute_single_pow_sumMem {β γ : VarT dep} (h9 : β ≠ γ) (m : Mon dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (sumMemRange10 Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((commute_singleOne Z γ _).symm).pow_right v
  · rw [singleZero_eq_single_zero]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((commute_pow Z β γ _ _).mul_right (commute_pow_slice Z h9.symm k v))

theorem sumMem_mul_singleZero_eq (β : VarT dep) (u : VarT dep → ℕ) :
    sumMemRange10 Z h β * singleZeroRingHomTheoremCarrierEq Z (Z.G.π u) = if u β ≤ powOneMul p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (powOneMul p h β - u β)) *
        singleZeroRingHomTheoremCarrierEq Z (Z.G.π u) else 0 := by
  classical
  have arg18 : ∀ v, singleOneDef Z β ^ v * singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ (powOneMul p h β - v) * slice Z β v) *
      singleZeroRingHomTheoremCarrierEq Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (powOneMul p h β - u β)) * singleZeroRingHomTheoremCarrierEq Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, prOf_mul_eq_mem]
    by_cases fn94 : u β = v
    · subst fn94
      simp only [Set.mem_ofPred_eq, ite_true, singleOneDef, AddMonoidAlgebra.single_pow, one_pow,
        singleZero_eq_single_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [fn94]
  rw [sumMemRange10, Finset.sum_mul]
  simp only [arg18]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem absEq_sumMem_mul_singleZero (u : VarT dep → ℕ) (l : List (VarT dep)) (hl : l.Nodup) :
    absEqGtOneAbs Z (sumMemRange10 Z h) l * singleZeroRingHomTheoremCarrierEq Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ powOneMul p h β then AddMonoidAlgebra.single (mapEqGtSingleSum l u)
        (mapEqGtPowProd Z l fun β => powOneMul p h β - u β) * singleZeroRingHomTheoremCarrierEq Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [absEqGtOneAbs, mapEqGtSingleSum, mapEqGtPowProd, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [absEqGtOneAbs, mul_assoc, sumMem_mul_singleZero_eq]
    by_cases hβ : u β ≤ powOneMul p h β
    · rw [ite_eq_left hβ]
      have hc := commute_absEq Z (sumMemRange10 Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (powOneMul p h β - u β))) l
        fun γ hγ => (commute_single_pow_sumMem Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases c3 : ∀ γ ∈ l, u γ ≤ powOneMul p h γ
      · have h9 : ∀ γ ∈ β :: l, u γ ≤ powOneMul p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, c3 γ hγ]
        rw [ite_eq_left c3, ite_eq_left h9, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [mapEqGtSingleSum, mapEqGtPowProd]
      · rw [ite_eq_right c3, ite_eq_right fun h' => c3 fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def fn211 (dep : ι → ℕ) : List (VarT dep) :=
  (Finset.univ : Finset (VarT dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def fn194 : AddMonoidAlgebraCarrierEqMon Z := absEqGtOneAbs Z (sumMemRangePowOneAdd Z h) (fn211 dep)

omit [DecidableEq ι] in
theorem dep_perm_univ_finset : (fn211 dep).Perm (Finset.univ : Finset (VarT dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem dep_nodup : (fn211 dep).Nodup := dep_perm_univ_finset.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem mem_dep (β : VarT dep) : β ∈ fn211 dep :=
  dep_perm_univ_finset.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem dep_pairwise_eq_gt : (fn211 dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : VarT dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (VarT dep)).toList
  unfold fn211
  simpa using this

theorem dep_toFinset_eq_univ : (fn211 dep).toFinset = Finset.univ := by
  ext β; simp [mem_dep]

def fn96 (p : ℕ) (β : VarT dep) : ι → ℝ := fun l => indWt {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem not_mem_insert {β : VarT dep} {S : Finset (VarT dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : Mon dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := lt9 Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section Sec130
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : VarT dep → V)

theorem mulCoeff_sumMem_singleOne (β : VarT dep) (S : Finset (VarT dep)) :
    MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt S) (singleOneDef Z β) (wt β) :=
  mulCoeff_single_one β

theorem mulCoeff_sumMem_singleZero_sumMem {β : VarT dep} {S : Finset (VarT dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt S) (singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β)) x := by
  rw [sumMemSupportDefSlice, map_sum]
  refine mulCoeff_sum_mem _ fun s hs => ?_
  rw [singleZero_eq_single_zero]
  refine mulCoeff_single_zero (Z.mulEqAdd β s) fun t => ?_
  rw [sumMem_add_eq_sumMem wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem mulCoeff_sumMem_insert_singleZero {β : VarT dep} {S : Finset (VarT dep)} (hβ : β ∉ S) (k v : ℕ) :
    MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S))
      (singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : MulCoeffMul Z.G wt (sumMemSmul wt (insert β S)) (sumMemSmul wt (insert β S))
      (singleZeroRingHomTheoremCarrierEq Z (Z.ν β ^ k)) 0 := by
    rw [singleZero_eq_single_zero]
    exact mulCoeff_single_zero (pow_single Z β k) fun t => by
      rw [sumMem_add_single_eq wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S))
      (singleZeroRingHomTheoremCarrierEq Z (slice Z β v)) (-(v • wt β)) := by
    rw [singleZero_eq_single_zero, slice]
    exact mulCoeff_single_zero_prOf fun t ht => by
      rw [sumMem_insert_eq_sumMem wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem mulCoeff_sumMem_insert_sumMem2 {β : VarT dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (VarT dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S)) (sumMemRangePowOneAdd Z h β) 0 := by
  have hA := (mulCoeff_sumMem_singleOne Z wt β (insert β S)).aux36
    (mulCoeff_sumMem_singleZero_sumMem Z wt (fun s hs => not_mem_insert Z hS hs) hwt)
  refine mulCoeff_sum_mem _ fun v _ => ((hA.pow v).mul (mulCoeff_sumMem_insert_singleZero Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem mulCoeff_sumMem_insert_sumMem_zero (β : VarT dep) {S : Finset (VarT dep)} (hβ : β ∉ S) :
    MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S)) (sumMemRange10 Z h β) 0 :=
  mulCoeff_sum_mem _ fun v _ => (((mulCoeff_sumMem_singleOne Z wt β (insert β S)).pow v).mul
    (mulCoeff_sumMem_insert_singleZero Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem mulCoeff_sumMem_insert_sumMem {β : VarT dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (VarT dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S))
      (sumMemRangePowOneAdd Z h β - sumMemRange10 Z h β) (wt β) := by
  have hd := fun s hs => not_mem_insert Z hS (β := β) (s := s) hs
  have hB := mulCoeff_sumMem_singleOne Z wt β (insert β S)
  have hA := hB.aux36 (mulCoeff_sumMem_singleZero_sumMem Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : MulCoeffMul Z.G wt (sumMemSmul wt (insert β S)) (sumMemSmul wt (insert β S))
      (singleOneDef Z β - singleZeroRingHomTheoremCarrierEq Z (sumMemSupportDefSlice Z β) - singleOneDef Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact mulCoeff_zero.aux36 (mulCoeff_sumMem_singleZero_sumMem Z wt hd hwt)
  rw [sumMemRangePowOneAdd, sumMemRange10, ← Finset.sum_sub_distrib]
  refine mulCoeff_sum_mem _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.mulCoeff_pow_sub_pow hB hAB v).mul (mulCoeff_sumMem_insert_singleZero Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem mulCoeff_sumMem_union_toFinset (F : VarT dep → AddMonoidAlgebraCarrierEqMon Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S)) (F β) 0)
    (l : List (VarT dep)) : ∀ S : Finset (VarT dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (S ∪ l.toFinset)) (absEqGtOneAbs Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [absEqGtOneAbs] using (mulCoeff_one_zero fun _ => le_rfl :
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS h6 h8
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h6
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) h6.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h6.1 b hb, h8 γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => h8 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [absEqGtOneAbs] using hl.mul hβ

theorem mulCoeff_sumMem_union_toFinset_of_finset_varT (F F₀ : VarT dep → AddMonoidAlgebraCarrierEqMon Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (VarT dep)) : ∀ S : Finset (VarT dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      MulCoeffMul Z.G wt (sumMemSmul wt S) (sumMemSmul wt (S ∪ l.toFinset))
        (absEqGtOneAbs Z F l - absEqGtOneAbs Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [absEqGtOneAbs] using mulCoeff_zero
  | cons β l ih =>
    intro S hnd hS h6 h8
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at h6
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have h9 : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [h6.1 b hb, h8 γ hγ b (List.mem_cons_of_mem _ hb)]
    have h10 := hS β (by simp)
    have h11 : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => h8 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem h6.2 h9
    have h₂ := mulCoeff_sumMem_union_toFinset Z wt F₀ hF₀ l (insert β S) hnd.2 hmem h6.2 h9
    rw [e] at h₁ h₂
    have split : absEqGtOneAbs Z F (β :: l) - absEqGtOneAbs Z F₀ (β :: l) =
        (absEqGtOneAbs Z F l - absEqGtOneAbs Z F₀ l) * F β + absEqGtOneAbs Z F₀ l * (F β - F₀ β) := by
      simp only [absEqGtOneAbs]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S h10 h11)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S h10 h11)).mono (le_of_eq (add_zero _).symm))

theorem mulCoeff_sumMem_empty_sumMem
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    MulCoeffMul Z.G wt (sumMemSmul wt ∅) (sumMemSmul wt Finset.univ) (fn194 Z h) 0 := by
  have := mulCoeff_sumMem_union_toFinset Z wt (sumMemRangePowOneAdd Z h)
    (fun β _ hβ hS => mulCoeff_sumMem_insert_sumMem2 Z h wt (hwt β) hβ hS) (fn211 dep) ∅ dep_nodup
    (by simp) dep_pairwise_eq_gt (by simp)
  rwa [Finset.empty_union, dep_toFinset_eq_univ] at this
end Sec130

end Struct54
end Arithmetic2.Assembly.NSAddMonoidAlgebra

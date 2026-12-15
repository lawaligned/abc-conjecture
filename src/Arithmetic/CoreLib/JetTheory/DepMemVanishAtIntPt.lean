module
public import Arithmetic.CoreLib.JetTheory.TransRenameEqRename

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.FactPrimeLtImp
open MvPolynomial NSAux32

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section Sec114
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : RFiltration S} {m : ℕ} {σ : Type}

theorem leCoeff_zero_wittVector (c : ℤ) : LeCoeffMemMulPow Φ 0 m (c : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.aux167 _

theorem leCoeff_mul_aeval (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, LeCoeffMemMulPow Φ γ m (u i))
    {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : LeCoeffMemMulPow Φ (e₀ * γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine LeCoeffMemMulPow.aux16 fun a ha => ?_
  have h6 : ∀ s : Finset σ, LeCoeffMemMulPow Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using LeCoeffMemMulPow.one_one
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).aux409 (by push_cast; ring)
  refine ((leCoeff_zero_wittVector _).mul (h6 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem leCoeff_aeval_sub_aeval (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, LeCoeffMemMulPow Φ 0 m (c i)) (hu : ∀ i, LeCoeffMemMulPow Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    LeCoeffMemMulPow Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, LeCoeffMemMulPow Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using LeCoeffMemMulPow.trivObj
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) = (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have l2 : LeCoeffMemMulPow Φ 0 m (aeval c P) := by simpa using leCoeff_mul_aeval hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).aux409 (add_zero γ)).add ((l2.mul (hu i)).aux409 (zero_add γ))

theorem aeval_eq_aeval_eq_gt {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

theorem aeval_intPt_eq_eval (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (intPt p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have := aeval_eq_aeval_eq_gt (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm

theorem frobIter_intPt_eq_intPt {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : WittPt.frobIter k (intPt p S z) = intPt p S z := by
  funext l
  exact Function.iterate_fixed (map_intCast _ _) _

theorem frobIter_sub_eq_frobIter {ι : Type} (k : ι → ℕ) (x y : WittPt p ι S) : WittPt.frobIter k (x - y) = WittPt.frobIter k x - WittPt.frobIter k y := by
  funext l
  exact iterate_map_sub _ _ _ _

theorem frobIter_coeff_eq_coeff_pow [CharP S p] {ι : Type} (k : ι → ℕ) (x : WittPt p ι S) (l : ι) (j : ℕ) :
    (WittPt.frobIter k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff _ _ _

theorem frobIter_coeff_mem_mul [CharP S p] {ι : Type} (k : ι → ℕ) (x : WittPt p ι S) (l : ι) {γ : ℤ} (h : LeCoeffMemMulPow Φ γ m (x l))
    {j : ℕ} (hj : j ≤ m) : (WittPt.frobIter k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [frobIter_coeff_eq_coeff_pow]
  convert Φ.pow (h j hj) (p ^ k l) using 2
  push_cast
  ring
end Sec114

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def fn165 (Ξ : ι → MvPolynomial (Fin d) ℤ) : WittPt p ι (Alg K fun _ : Fin d => n) :=
  WittPt.frobIter (fun l => n - dep l) fun l => aeval (genPt p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem intPt_dep_eq_dep (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : Alg K dep) :
    ev K _ (intPt p K z) (ev K dep (fn165 p n K dep Ξ) R) = ev K dep (intPt p K fun l => eval z (Ξ l)) R := by
  rw [eq_map_ringHom, ← frobIter_intPt_eq_intPt fun l => n - dep l]
  refine DFunLike.congr_fun (eq152 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) (intPt p K z) : _ →+* K)
      (aeval (genPt p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (intPt p K (fun l => eval z (Ξ l)) l) := by
    rw [intPt, ← aeval_intPt_eq_eval, aeval_eq_aeval_eq_gt, aeval_eq_aeval_eq_gt, aeval_eq_aeval_eq_gt]
    congr 2
    funext i
    exact truncate_dep_map_dep (K := K) (dep := fun _ : Fin d => n) (intPt p K z) i
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, frobIter_coeff_eq_coeff_pow, WittPt.map, WittVector.map_coeff, fn165,
    frobIter_coeff_eq_coeff_pow, map_pow, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sum_pow_sub_dep (hn : ∀ l, dep l ≤ n) (a : Mon dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (pdeg p a l : ℤ) : ℤ) : ℝ) * p = wdeg p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [wdeg_eq_sum_pdeg_div]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp

theorem weight_oneMem_univ_mul (a : Mon fun _ : Fin d => n) :
    ((Finsupp.weight (oneMemPow p n Finset.univ) a : ℕ) : ℝ) * p = wdeg p 1 a * (p : ℝ) ^ n := by
  rw [← indWt_univ_finset_eq_one]
  exact weight_oneMem_mul_eq (fun _ => le_rfl) _ a

theorem dep_mem_wtLE_one_mul (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h6 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ} {R : Alg K dep}
    (hR : R ∈ wtLE p dep K 1 N) : ev K dep (fn165 p n K dep Ξ) R ∈ wtLE p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (eq59 p (fun _ : Fin d => n) K n Finset.univ).F := monotone_eqCarrier4 _
  have h : ev K dep (fn165 p n K dep Ξ) R ∈
      (eq59 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine dep_mem _ hm (fun c => mem_eqCarrier_zero3 _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frobIter_coeff_mem_mul (fun l => n - dep l) (fun l => aeval (genPt p (fun _ : Fin d => n) K) (Ξ l)) l
        (leCoeff_mul_aeval hm zero_le_one (fun i => ?_) (h6 l)) (le_refl j)
      simpa using leCoeff_dep_mem_pow (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_pow_sub_dep hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_wtLE_dep_iff.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  have h1 := mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
  rw [weight_eq_eq_weight, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, weight_oneMem_univ_mul] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem dep_mem_vanishAt_intPt (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : Alg K dep}
    (hR : R ∈ vanishAt dep K (intPt p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (fn165 p n K dep Ξ) R ∈ vanishAt _ K (intPt p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := eqEqCarrierVarT (fun _ : Fin d => n) K n Finset.univ (intPt p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotone_eqCarrier4 _ hxy hQ
  have hK : ∀ c : K, algebraMap K _ c ∈ Φ.F 0 := fun c => by
    change translate _ K (intPt p K ω) (algebraMap K _ c) ∈ (eqCarrierEqAbsMem K _).F 0
    rw [AlgHom.commutes]
    exact mem_eqCarrier_zero3 _ c
  set η : WittPt p ι (Alg K fun _ : Fin d => n) := WittPt.frobIter (fun l => n - dep l)
    ((fun l => aeval (genPt p (fun _ : Fin d => n) K) (Ξ l)) - intPt p _ fun l => eval ω (Ξ l)) with hη
  have e : fn165 p n K dep Ξ = WittPt.map (algebraMap K _) (intPt p K fun l => eval ω (Ξ l)) + η := by
    rw [hη, frobIter_sub_eq_frobIter, frobIter_intPt_eq_intPt, WittPt.map_intPt_eq_intPt, fn165, add_sub_cancel]
  have h : ev K dep η (translate dep K (intPt p K fun l => eval ω (Ξ l)) R) ∈ Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine dep_mem Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frobIter_coeff_mem_mul (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply, intPt, ← aeval_intPt_eq_eval]
      refine leCoeff_aeval_sub_aeval hm (by norm_num) (fun i => leCoeff_zero_wittVector _) (fun i => ?_) _
      have := leCoeff_eqEq_dep_mem (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ (intPt p K ω) i
        (hj.trans_le (hn l))
      rwa [WittPt.map_intPt_eq_intPt, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_pow_sub_dep hn]
      exact mul_lt_mul_of_pos_right (mem_wtGT_dep_iff.1 hR a ha) (by positivity)
  rw [dep_translate_dep_eq, ← e] at h
  refine mem_wtGT_dep_iff.2 fun a ha => ?_
  have h1 := mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
  have h2 : Finsupp.weight (fun v => -(oneMemPow p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (oneMemPow p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_eq_eq_weight]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, weight_oneMem_univ_mul] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end CoreLib.JetTheory.Jet.FactPrimeLtImp

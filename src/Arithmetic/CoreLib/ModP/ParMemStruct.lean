module

public import Arithmetic.CoreLib.ModP.AbsExistsAdmissibleWtAndEq
public import Arithmetic.CoreLib.ModP.OppositeFlatZeroMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSGeneralPosition2
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPosition (T : ∀ l : Λ, Zero3 D n η l) (E : Omega → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | fn125 (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPosition T E ((T l).G j E) (fn244 D n (ltWindowIndZeroDef η l j) E)
  | Pred41 : GeneralPosition T E (eqGtOneSubSum D n η Λ E) (eqGtOneSubSum D n η Λ E)
  | top : GeneralPosition T E (ofRV W E) (ofRV W E)
def cone2 (T : ∀ l : Λ, Zero3 D n η l) (E : Omega → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (GeneralPosition T E) x y}
structure ParMemStruct (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, Struct39 p η l
  field101 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l'

variable (T : ∀ l : Λ, Zero3 D n η l) (E : Omega → ZMod (p ^ n))
theorem aux492 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ cone2 T E := ⟨_, .gen (.fn125 l hj)⟩
theorem aux410 : ofRV W E ∈ cone2 T E := ⟨_, .gen .top⟩
theorem span_generalPosition_bigSum_univ (a : Λ × Fin n → ℝ≥0) : Span (GeneralPosition T E) (bigSumUnivFinEqGt T a E)
    (bigSum Finset.univ fun q => a q • fn244 D n (ltWindowIndZeroDef η q.1 (q.2 + 1)) E) :=
  Span.bigSum fun q _ => .smul _ (.gen (.fn125 q.1 q.2.2))
theorem mem62 (a : Λ × Fin n → ℝ≥0) : bigSumUnivFinEqGt T a E ∈ cone2 T E := ⟨_, span_generalPosition_bigSum_univ T E a⟩

variable [W.IsDense] {E} (hE : IsUniform E)
include hE
omit T in
theorem dependsOnRV3 : DependsOnRV E (eqGtOneSubSum D n η Λ E) := (eqvIs4 fun _ => admissibleWt_oneSub).eqv.dependsOnRV hE
theorem GeneralPosition.dependsOnRV {T : ∀ l : Λ, Zero3 D n η l} {x y : W.M.F} (h : GeneralPosition T E x y) : DependsOnRV E x := by
  cases h with
  | fn125 l hj => exact ((T l).eqvIs3 _ hj).eqv.dependsOnRV hE
  | Pred41 => exact dependsOnRV3 hE
  | top => exact dependsOnRV_ofRV hE.1

theorem zero_le_inner_6 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : DependsOnRV E u) : 0 ≤ inner_ ((T l).G j E) u :=
  zero_le_inner_9 ((T l).eqvIs3 j hj) ((T l).field126 j j le_rfl hj) hE (hu.existsDepends hE.1)
theorem mul_logRatio_le_inner_ (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * logRatio η ≤ inner_ ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := nrm_comp_pow_sub (ϱ := 1) ((T l).eqvIs3 j hn) (by simpa using (T l).ofRV3 j hn) hE.1 (f := id) hE
    (((T l).eqvIs3 j' hj').eqv.dependsOnRV hE) (isUniform_of_isUniform_iff.1 (le_iff_le3.1 ((T l).field126 j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).inner_OfRV j hn E hE).2] at this

variable {T} (h : ParMemStruct p η Λ)
include h
private theorem inner__le_inner_3 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPosition T E x y) :
    inner_ (fn244 D n (ltWindowIndZeroDef η l j) E) y ≤ inner_ ((T l).G j E) x := by
  have fix := hx.dependsOnRV hE
  cases hx with
  | Pred41 => exact (inner__eq_zero21 hE l.2 hj).trans_le (zero_le_inner_6 T hE l hj fix)
  | top => rw [inner__ofRV_eq_mul hE (h.par l l.2) hj, inner__eq_inner_, ((T l).inner_OfRV j hj E hE).1]
  | @fn125 l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with h6 | h6
      · exact (inner__ltWindow_eq_mul hE (h.par l l.2) h6 hj').trans_le (mul_logRatio_le_inner_ T hE l h6 hj')
      · rw [inner__eq_inner_, inner__eq_inner_ ((T l).G j E)]
        exact (inner__ltWindow_eq_mul hE (h.par l l.2) h6 hj).trans_le (mul_logRatio_le_inner_ T hE l h6 hj)
    · exact (inner__eq_inner__inner_ hE h.field101 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (zero_le_inner_6 T hE l hj fix)

private theorem inner__le_inner_4 {x y x' y' : W.M.F} (hx : GeneralPosition T E x y) (hx' : GeneralPosition T E x' y') : inner_ y y' ≤ inner_ x x' := by
  cases hx with
  | fn125 l hj => exact inner__le_inner_3 hE h l hj hx'
  | Pred41 =>
    cases hx' with
    | fn125 l hj => rw [inner__eq_inner_, inner__eq_inner_ (eqGtOneSubSum D n η Λ E)]; exact inner__le_inner_3 hE h l hj .Pred41
    | Pred41 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | fn125 l hj => rw [inner__eq_inner_, inner__eq_inner_ (ofRV W E)]; exact inner__le_inner_3 hE h l hj .top
    | Pred41 => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem bigSum_oppositeFlat : ∃ x2, OppositeFlatZeroMem (bigSumRangeEq2 W n E) x2 (absExistsAdmissibleWtAndEq D E) (GeneralPosition T E) ∧
    ∀ u : W.M.F, RenSmulEq u → RFiltration.Pred64 (bigSumRangeEq2 W n E) x2 u ∧ inner_ (bigSumRangeEq2 W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  obtain ⟨opposite2, fn165, h8, pred5, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hE hB
  refine ⟨bigSumRangeEqGtOfRV W n B E, ⟨opposite2, zeroMem_absExists2 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => inner__le_inner_4 hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact pred5 γ hγ
  · cases hx with
    | fn125 l hj => exact ⟨_, admissibleWt4 l _, rfl⟩
    | Pred41 => exact ⟨_, fun _ => admissibleWt_oneSub, rfl⟩
    | top => exact ⟨_, fun _ => admissibleWt_one, (eq_gt_one_eq_ofRV hE).symm⟩
  · cases hx with
    | fn125 l hj => exact (T l).field132 _ hj E hE
    | Pred41 => exact Eq7.aux37 _ _
    | top => exact Eq7.aux37 _ _
  · have := pred_and_inner__eq opposite2 ⟨fn165.1, fn165.2.existsSupported hE.1⟩ ⟨h8.1, h8.2.existsSupported⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem zeroMem_cone2 : ZeroMemSmulGeZero (cone2 T E) :=
  let ⟨_, G, _⟩ := bigSum_oppositeFlat T hE h
  G.zeroMem_abs_exists_span

theorem inPolar_and_dependsOnRV {x : W.M.F} (hx : x ∈ cone2 T E) : InPolar x ∧ DependsOnRV E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := bigSum_oppositeFlat T hE h
  refine ⟨?_, hx.mem36 (zeroZero_abs_dependsOnRV_and E).1 fun _ _ hS => hS.dependsOnRV hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.mem10 hx
  simpa using (G.aux369 hx).inPolar G.opposite2 (G.pred5 _ (G.mem10 hx)) ((eqvIs4 hγ).inPolar E hE) inv 0

variable (T)
theorem inner__eq_min_mul (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    inner_ ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * logRatio η else 0 := by
  obtain ⟨_, G, -⟩ := bigSum_oppositeFlat T hE h
  rw [G.inner__eq_inner_11 (.gen (.fn125 l hj)) (.gen (.fn125 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h6 | h6
    · rw [inner__ltWindow_eq_mul hE (h.par l l.2) h6 hj', min_eq_left h6]
    · rw [inner__eq_inner_, inner__ltWindow_eq_mul hE (h.par l l.2) h6 hj, min_eq_right h6]
  · exact inner__eq_inner__inner_ hE h.field101 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem bigSum_univ_eq_gt_eqGt_eq_ofRV : bigSum Finset.univ (fun l => (T l).G n E) ⊞₂ eqGtOneSubSum D n η Λ E = ofRV W E := by
  obtain ⟨_, G, -⟩ := bigSum_oppositeFlat T hE h
  refine G.eq385 ?_ (.gen .top)
  rw [← bigSum_univ_eq_gt_ltWindow_eqGt_eq (D := D) hE h.field101]
  exact .box (Span.bigSum fun l _ => .gen (.fn125 l le_rfl)) (.gen .Pred41)

theorem bigSum_eq_gt_sum (a : Λ × Fin n → ℝ≥0) : Eq7 (bigSumRangeEq2 W n E) (bigSumUnivFinEqGt T a E)
    (fn244 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • windowInd η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := bigSum_oppositeFlat T hE h
  have := G.aux369 (span_generalPosition_bigSum_univ T E a)
  simp only [← smul_eq_smul23 hE (admissibleWt4 _ _)] at this
  rw [bigSum_eq_gt_eq hE _ (γ := fun q : Λ × Fin n => a q • ltWindowIndZeroDef η q.1 (q.2 + 1)) fun q i =>
    (admissibleWt4 _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, ltWindowIndZeroDef, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem smul_add_one (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ cone2 T E :=
  (zeroMem_cone2 T hE h).smul _ _ (aux492 T E q.1 q.2.2)
theorem add_eq_add (a b : Λ × Fin n → ℝ≥0) : bigSumUnivFinEqGt T (a + b) E = bigSumUnivFinEqGt T a E ⊞₂ bigSumUnivFinEqGt T b E := by
  rw [bigSumUnivFinEqGt, bigSumUnivFinEqGt, bigSumUnivFinEqGt,
    ← (zeroMem_cone2 T hE h).bigSum_eq_bigSum_eq_gt (fun q _ => smul_add_one T hE h a q) fun q _ => smul_add_one T hE h b q]
  exact bigSum_eq_bigSum4 fun q _ => (smul_eq_add_smul5 _ _ _).symm
theorem eqGt_single_eq_smul {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    bigSumUnivFinEqGt T a E = a q • (T q.1).G (q.2 + 1) E :=
  (zeroMem_cone2 T hE h).bigSum_eq3 (Finset.mem_univ q) (smul_add_one T hE h a q) fun q' _ e => by
    rw [ha q' e, MetricCone.zero_ge_zero_smul]
theorem inner__eq_sum_mul {z : W.M.F} (hz : z ∈ cone2 T E) (a : Λ × Fin n → ℝ≥0) :
    inner_ z (bigSumUnivFinEqGt T a E) = ∑ l, ∑ j, a (l, j) * inner_ z ((T l).G (j + 1) E) := by
  rw [bigSumUnivFinEqGt, (zeroMem_cone2 T hE h).sum_mem_inner__inner__bigSum hz fun q _ => smul_add_one T hE h a q, Fintype.sum_prod_type]
  simp only [inner__smul_eq_mul_inner_2]
theorem inner__bigSum_eq_sum_mul_min_add (a b : Λ × Fin n → ℝ≥0) : inner_ (bigSumUnivFinEqGt T a E) (bigSumUnivFinEqGt T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η := by
  rw [inner__eq_inner_, inner__eq_sum_mul T hE h (mem62 T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner__eq_inner_, inner__eq_sum_mul T hE h (aux492 T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [inner__eq_min_mul T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [inner__eq_min_mul T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem inner__bigSum_ofRV_eq (a : Λ × Fin n → ℝ≥0) :
    inner_ (bigSumUnivFinEqGt T a E) (ofRV W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * logRatio η := by
  rw [inner__eq_inner_, inner__eq_sum_mul T hE h (aux410 T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).inner_OfRV _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem eqvIs_bigSum (a : Λ × Fin n → ℝ≥0) : EqvIsUniformImp (bigSumUnivFinEqGt T a) where
  eqv g E hE := by
    rw [bigSumUnivFinEqGt, smul_bigSum_eq_bigSum]
    exact bigSum_eq_bigSum4 fun q _ => by rw [smul_comm, ((T q.1).eqvIs3 _ q.2.2).eqv g E hE]
  inPolar E hE := (inPolar_and_dependsOnRV hE h (mem62 T E a)).1

omit [W.IsDense] hE h
theorem zero_eq_zero7 (E : Omega → ZMod (p ^ n)) : bigSumUnivFinEqGt T 0 E = 0 := bigSum_eq_zero2 fun _ _ => MetricCone.zero_ge_zero_smul _
theorem smulEq2 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : Omega → ZMod (p ^ n)) : bigSumUnivFinEqGt T (t • a) E = t • bigSumUnivFinEqGt T a E := by
  rw [bigSumUnivFinEqGt, bigSumUnivFinEqGt, smul_bigSum_eq_bigSum_eq_gt_smul]
  exact bigSum_eq_bigSum4 fun q _ => mul_smul _ _ _
theorem bigSum_eq_gt_mul (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : IsUniform E) :
    bigSumUnivFinEqGt T a (fun ω => β * E ω) = bigSumUnivFinEqGt T a E :=
  bigSum_eq_bigSum4 fun q _ => by rw [(T q.1).field121 _ q.2.2 β E hE]
theorem bigSum_eq_bigSum6 (a : Λ × Fin n → ℝ≥0) {E E' : Omega → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    bigSumUnivFinEqGt T a E = bigSumUnivFinEqGt T a E' :=
  bigSum_eq_bigSum4 fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, MetricCone.zero_ge_zero_smul, MetricCone.zero_ge_zero_smul]
    · rw [(T q.1).le26 _ q.2.2 E E' (e q.1 q.2 h0)]

end CoreLib.ModP.NSGeneralPosition2

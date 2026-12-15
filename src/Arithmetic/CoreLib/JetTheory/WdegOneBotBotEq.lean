module
public import Arithmetic.CoreLib.JetTheory.SpanAbsLeSpanAbs
public import Arithmetic.CoreLib.JetTheory.EqAndMemSupport

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.AuxPoly
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep arg9 : ι → ℕ} {K : Type} [Field K]

def fn120 (h : ∀ l, arg9 l ≤ dep l) (v : VarT arg9) : VarT dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem injective12 (h : ∀ l, arg9 l ≤ dep l) : Function.Injective (fn120 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : VarT dep => w.1) huv)

variable (p) in
def eqGtPowDepOne (h : ∀ l, arg9 l ≤ dep l) : Mon arg9 →+ Mon dep :=
  up (fn120 h) fun v => p ^ (dep v.1.1 - arg9 v.1.1)

theorem injective_eqGt4 (h : ∀ l, arg9 l ≤ dep l) : Function.Injective (eqGtPowDepOne p h) :=
  injective4 (injective12 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem wdeg_one_eqGt_eq (h : ∀ l, arg9 l ≤ dep l) (a : Mon arg9) : wdeg p 1 (eqGtPowDepOne p h a) = wdeg p 1 a := by
  refine weight_eq_weight (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - arg9 v.1.1) * (p : ℝ) ^ arg9 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, varWt, fn120, Nat.cast_pow]
  rw [hd]
  field_simp

def bot_bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : VarT dep := ⟨(l, 0), h0 l⟩

theorem wdeg_one_botBot_eq (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    wdeg p 1 (up (bot_bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (weight_eq_weight (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, varWt, bot_bot, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem update_dep_sub_one [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem frobIter_add_eq_frobIter_add_frobIter {S : Type} [CommRing S] (i : ι → ℕ) (x y : WittPt p ι S) :
    WittPt.frobIter i (x + y) = WittPt.frobIter i x + WittPt.frobIter i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem genPt_one_coeff_one_eq {A : Type} [CommRing A] (v : VarT dep) : (genPt p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [genPt, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, arg9 l ≤ dep l} {φ : Alg K arg9 →ₐ[K] Alg K dep}

theorem map_eq3 (hφ : ∀ v, φ (X v) = X (fn120 h v) ^ p ^ (dep v.1.1 - arg9 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : WittPt p ι S) (Q : Alg K arg9) :
    ev K dep z (φ Q) = ev K arg9 (WittPt.frobIter (fun l => dep l - arg9 l) z) Q := by
  have : (ev K dep z).comp φ = ev K arg9 (WittPt.frobIter (fun l => dep l - arg9 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, eq_one_coeff_one, eq_one_coeff_one, WittPt.frobIter, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem dep_map_alg_dep (R : Alg K dep) :
    ev K dep (WittPt.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K)) R = C R := by
  have := eq_map_ringHom (IsScalarTower.toAlgHom K (Alg K dep) (Alg (Alg K dep) dep)) (genPt p dep K) R
  rw [genPt_eq] at this
  exact this.symm

theorem field_dep_eq_sum [CharP K p] (hφ : ∀ v, φ (X v) = X (fn120 h v) ^ p ^ (dep v.1.1 - arg9 v.1.1)) (Q : Alg K arg9)
    {s : Finset (Mon arg9)} (hs : (field42 p arg9 K Q).support ⊆ s) :
    field42 p dep K (φ Q) = ∑ I ∈ s, monomial (eqGtPowDepOne p h I) (φ (D p K I Q)) := by
  rw [field42, map_eq3 hφ, frobIter_add_eq_frobIter_add_frobIter, mul_mul _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K arg9 (WittPt.frobIter (fun l => dep l - arg9 l) (genPt p dep (Alg K dep))) (monomial I 1) =
      monomial (eqGtPowDepOne p h I) 1 := by
    refine monomial_one_eq_monomial (fun v => ?_) I
    rw [eq_one_coeff_one, WittPt.frobIter, WittVector.iterate_frobenius_coeff, ← genPt_one_coeff_one_eq (p := p) (fn120 h v)]
    rfl
  rw [hm, ← map_eq3 hφ, dep_map_alg_dep, C_mul_monomial, mul_one]

theorem eq_eqGt [CharP K p] (hφ : ∀ v, φ (X v) = X (fn120 h v) ^ p ^ (dep v.1.1 - arg9 v.1.1)) (I : Mon arg9)
    (Q : Alg K arg9) : φ (D p K I Q) = D p K (eqGtPowDepOne p h I) (φ Q) := by
  classical
  rw [eq_field_dep_coeff (eqGtPowDepOne p h I), field_dep_eq_sum hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ tendstoAtTop
  rw [coeff_monomial, ite_eq_right ((injective_eqGt4 h).ne tendstoAtTop)]

theorem mem_spanAbs [CharP K p] (hφ : ∀ v, φ (X v) = X (fn120 h v) ^ p ^ (dep v.1.1 - arg9 v.1.1)) {c : ℝ}
    {Q R : Alg K arg9} (hR : R ∈ spanAbsExistsMonDep p c Q) : φ R ∈ spanAbsExistsMonDep p c (φ Q) := by
  have hle : spanAbsExistsMonDep p c Q ≤ (spanAbsExistsMonDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, eq_eqGt hφ]
    exact mem34 (by rwa [wdeg_one_eqGt_eq]) _
  exact hle hR

theorem eq321 [Finite ι] (hφ : ∀ v, φ (X v) = X (fn120 h v) ^ p ^ (dep v.1.1 - arg9 v.1.1))
    {R : Alg K dep} {γ : ℝ} (hγ : R ∈ wtEq p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : VarT dep, arg9 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : VarT dep, p ^ (dep w.1.1 - arg9 w.1.1) ∣ b w) :
    ∃ Q ∈ wtEq p arg9 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := eq_and_mem_support hφ (R := R) fun b hb =>
    eq155 (injective12 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (fn120 h v)
  refine ⟨Q, mem_wtEq_dep_iff.2 fun a ha => ?_, hQ⟩
  rw [← wdeg_one_eqGt_eq h]
  exact mem_wtEq_dep_iff.1 hγ _ (hs a ha)

end CoreLib.JetTheory.Jet.AuxPoly

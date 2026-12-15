module
public import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
public import Arithmetic.CoreLib.JetTheory.ListTermConstraint

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

abbrev constDep (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def sigGenPtConstDep (v : Fin 3) (e : ℕ) : WittPt p (Fin 2) (Alg K (constDep 3 (m + 1))) :=
  ![sig v e (genPt p (constDep 3 (m + 1)) K) 0, sig v e (genPt p (constDep 3 (m + 1)) K) 1]

def oneZeroSucc_pos : VarT (constDep 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def restrictSupportAbsLeOneZeroDiv (s : ℝ) : Submodule K (Alg K (constDep 3 (m + 1))) := restrictSupport K {a | s ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m}

def iInfMonConstDep (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (Alg K (constDep 2 (m + 1))) :=
  ⨅ I : Mon (constDep 2 (m + 1)), (restrictSupportAbsLeOneZeroDiv p K m (g - (e + m + 1) * wdeg p 1 I)).comap
    ((ev K _ (sigGenPtConstDep p K m v e)).toLinearMap ∘ₗ D p K I)

def fn163 (r : ℕ) (l T s : ℝ) : Submodule K (Alg K (constDep 2 (m + 1))) :=
  (⨅ i : Fin 2, wtLE p _ K (indWt {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), iInfMonConstDep p K m v e (T * ((e - 1) * l - s * e))

def spanAbsExistsMemExists (r : ℕ) (l T s δ : ℝ) : Submodule K (Alg K (constDep 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ fn163 p K m r l T s, ∃ A ∈ wtLE p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : Alg K (constDep 2 (m + 1))}

theorem mem_iInf_iff_sigGen {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ iInfMonConstDep p K m v e g ↔
    ∀ I, ev K _ (sigGenPtConstDep p K m v e) (D p K I P) ∈ restrictSupportAbsLeOneZeroDiv p K m (g - (e + m + 1) * wdeg p 1 I) := by
  simp [iInfMonConstDep, Submodule.mem_iInf]

theorem mem_iInf_mul_sub : P ∈ fn163 p K m r l T s ↔ (∀ i : Fin 2, P ∈ wtLE p _ K (indWt {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ iInfMonConstDep p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [fn163, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_restrictSupport_iff_mem {Q : Alg K (constDep 3 (m + 1))} :
    Q ∈ restrictSupportAbsLeOneZeroDiv p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (oneZeroSucc_pos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem mem_restrictSupport4 {Q : Alg K (constDep 3 (m + 1))} (h : Q ∈ restrictSupportAbsLeOneZeroDiv p K m s) (hs : s' ≤ s) :
    Q ∈ restrictSupportAbsLeOneZeroDiv p K m s' :=
  mem_restrictSupport_iff_mem.2 fun a ha => hs.trans (mem_restrictSupport_iff_mem.1 h a ha)

omit [Fact p.Prime] in
private theorem mem_restrictSupport3 (Q : Alg K (constDep 3 (m + 1))) (hs : s ≤ 0) : Q ∈ restrictSupportAbsLeOneZeroDiv p K m s :=
  mem_restrictSupport_iff_mem.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mul_mem_restrictSupport_add {Q R : Alg K (constDep 3 (m + 1))} (h : Q ∈ restrictSupportAbsLeOneZeroDiv p K m s) (h' : R ∈ restrictSupportAbsLeOneZeroDiv p K m s') :
    Q * R ∈ restrictSupportAbsLeOneZeroDiv p K m (s + s') := by
  refine mem_restrictSupport_iff_mem.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := eq_add2 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (mem_restrictSupport_iff_mem.1 h b hb) (mem_restrictSupport_iff_mem.1 h' c hc)

private theorem wtLE2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Alg K dep}
    (h : Q ∈ wtLE p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hγ

private theorem one_alg_mem_wtLE_zero {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : Alg K dep) ∈ wtLE p dep K ω 0 := by
  simpa using pow_mem_wtLE_dep (p := p) (ω := ω) (γ := 0) (Q := (0 : Alg K dep)) (zero_mem _) 0

private theorem zero_le_wdeg_one2 {ι : Type} {dep : ι → ℕ} (a : Mon dep) : 0 ≤ wdeg p 1 a :=
  zero_le36 (fun _ => zero_le_one) a

private theorem mem_iInf6 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ iInfMonConstDep p K m v e g) (hg : g' ≤ g) :
    P ∈ iInfMonConstDep p K m v e g' :=
  mem_iInf_iff_sigGen.2 fun I => mem_restrictSupport4 (mem_iInf_iff_sigGen.1 h I) (by linarith)

private theorem mem_iInf_zero (v : Fin 3) (e : ℕ) (P : Alg K (constDep 2 (m + 1))) : P ∈ iInfMonConstDep p K m v e 0 := by
  refine mem_iInf_iff_sigGen.2 fun I => mem_restrictSupport3 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * wdeg p 1 I := mul_nonneg (by positivity) (zero_le_wdeg_one2 I)
  linarith

theorem mul_mem_iInf_add {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ iInfMonConstDep p K m v e g) (h' : P' ∈ iInfMonConstDep p K m v e g') :
    P * P' ∈ iInfMonConstDep p K m v e (g + g') := by
  refine mem_iInf_iff_sigGen.2 fun I => ?_
  rw [mul_eq_sum_mem2, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : wdeg p 1 I = wdeg p 1 q.1 + wdeg p 1 q.2 := by
    rw [← wdeg_add_eq_wdeg_add_wdeg, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine mem_restrictSupport4 (mul_mem_restrictSupport_add (mem_iInf_iff_sigGen.1 h q.1) (mem_iInf_iff_sigGen.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem mem_iInf_sub_add {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ iInfMonConstDep p K m v e g) (I : Mon (constDep 2 (m + 1))) :
    D p K I P ∈ iInfMonConstDep p K m v e (g - (e + m + 1) * wdeg p 1 I) := by
  refine mem_iInf_iff_sigGen.2 fun J => ?_
  rw [← Module.End.mul_apply, mul_eq_sum_mem_monAbs_eq_pdeg, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (mem_restrictSupport4 (mem_iInf_iff_sigGen.1 h L) (le_of_eq ?_))
  have h6 : pdeg p L = pdeg p J + pdeg p I := by simpa using hL
  have h8 : wdeg p 1 L = wdeg p 1 J + wdeg p 1 I := by
    simp only [wdeg_eq_sum_pdeg_div, h6, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h8]; ring

theorem one_alg_constDep_add : (1 : Alg K (constDep 2 (m + 1))) ∈ fn163 p K m r l 0 s := by
  refine mem_iInf_mul_sub.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact one_alg_mem_wtLE_zero
  · rw [zero_mul]; exact mem_iInf_zero v e 1

theorem mul_mem_add2 (h : P ∈ fn163 p K m r l T s) (h' : P' ∈ fn163 p K m r l T' s) : P * P' ∈ fn163 p K m r l (T + T') s := by
  obtain ⟨hd, fn94⟩ := mem_iInf_mul_sub.1 h
  obtain ⟨hd', hv'⟩ := mem_iInf_mul_sub.1 h'
  refine mem_iInf_mul_sub.2 ⟨fun i => ?_, fun v e he h9 => ?_⟩
  · rw [add_mul]; exact mul_mem_wtLE_dep_add (hd i) (hd' i)
  · rw [add_mul]; exact mul_mem_iInf_add (fn94 v e he h9) (hv' v e he h9)

theorem mem_add_one3 (h : P ∈ fn163 p K m r l T s) {I : Mon (constDep 2 (m + 1))} (hI : 2 * (m + 1) * wdeg p 1 I ≤ T) :
    D p K I P ∈ fn163 p K m r l T (s + 1) := by
  obtain ⟨hd, fn94⟩ := mem_iInf_mul_sub.1 h
  have hI0 : 0 ≤ wdeg p 1 I := zero_le_wdeg_one2 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine mem_iInf_mul_sub.2 ⟨fun i => wtLE2 (mem_wtLE_dep_sub I (hd i)) ?_, fun v e he h9 => mem_iInf6 (mem_iInf_sub_add (fn94 v e he h9) I) ?_⟩
  · have : 0 ≤ wdeg p (indWt {i}) I := zero_le36 (fun l => by unfold indWt; split_ifs <;> norm_num) I
    linarith
  · have h10 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     wdeg p 1 I ≤ 2 * (m + 1) * e * wdeg p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * wdeg p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem le_add_one3 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    fn163 p K m r l T' s ≤ fn163 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨h8, fn94⟩ := mem_iInf_mul_sub.1 h
  refine mem_iInf_mul_sub.2 ⟨fun i => wtLE2 (h8 i) ?_, fun v e he h9 => mem_iInf6 (fn94 v e he h9) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have h10 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem le_wtLE_one_mul : fn163 p K m r l T s ≤ wtLE p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := mem_iInf_mul_sub.1 h
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  have hsum : wdeg p 1 a = wdeg p (indWt {0}) a + wdeg p (indWt {1}) a := by
    simp [wdeg_eq_sum_pdeg_div, indWt, Fin.sum_univ_two]
  have h0 := mem_wtLE_dep_iff.1 (hd 0) a ha
  have h1 := mem_wtLE_dep_iff.1 (hd 1) a ha
  linarith

variable (p m) in
private def oneEqOneZeroPow (v : VarT (constDep 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem leCoeff6 (σ : ℤ) (t : Fin 3) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K fun v => σ * oneEqOneZeroPow p m v) (if t = 1 then 0 else σ) m (genPt p (constDep 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constDep 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : VarT (constDep 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (genPt p (constDep 3 (m + 1)) K t).coeff j = X w := by
    rw [genPt, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * oneEqOneZeroPow p m w := by
    by_cases ht : t = 1 <;> simp [oneEqOneZeroPow, w, ht]
  rw [hc, hw]
  exact NSAux32.mem_eqCarrier (R := K) (fun v => σ * oneEqOneZeroPow p m v) w

private theorem leCoeff5 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K fun v => σ * oneEqOneZeroPow p m v) σ m (sigGenPtConstDep p K m v e i) := by
  have h0 := leCoeff6 (p := p) (K := K) (m := m) σ 0
  have h1 := leCoeff6 (p := p) (K := K) (m := m) σ 1
  have h2 := leCoeff6 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).aux409 (δ := σ) (by ring)
  have hsub := hl.add h0.sub6
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem weight_oneEq_eq_sum_pdeg {v : Fin 3} {e : ℕ} {a : Mon (constDep 2 (m + 1))} {c : K}
    {b : Mon (constDep 3 (m + 1))} (hb : b ∈ (ev K _ (sigGenPtConstDep p K m v e) (monomial a c)).support) :
    Finsupp.weight (oneEqOneZeroPow p m) b = ∑ i, (pdeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (oneEqOneZeroPow p m) b ≤ σ * ∑ i, (pdeg p a i : ℤ) := by
    intro σ
    have h11 : ev K _ (sigGenPtConstDep p K m v e) (monomial a c) ∈
        (NSAux32.eqCarrierEqAbsMem K fun v => σ * oneEqOneZeroPow p m v).F (σ * ∑ i, (pdeg p a i : ℤ)) := by
      refine dep_mem (K := K) (dep := constDep 2 (m + 1)) (NSAux32.eqCarrierEqAbsMem K fun v => σ * oneEqOneZeroPow p m v) (NSAux32.monotone_eqCarrier4 _)
        (fun c => ?_) (z := sigGenPtConstDep p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact NSAux32.mem_eqCarrier_zero3 _ c
      · exact leCoeff5 σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h11 b hb
    have hσ : Finsupp.weight (fun v => σ * oneEqOneZeroPow p m v) b = σ * Finsupp.weight (oneEqOneZeroPow p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem wdeg_one_eq_weight_oneEq_mul_div {v : Fin 3} {e : ℕ} {I : Mon (constDep 2 (m + 1))} {b : Mon (constDep 3 (m + 1))}
    (hb : b ∈ (ev K _ (sigGenPtConstDep p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, wdeg p 1 a = (Finsupp.weight (oneEqOneZeroPow p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + wdeg p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h6⟩ := pdeg_eq_pdeg_add2 ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_oneEq_eq_sum_pdeg hb']
  simp only [wdeg_eq_sum_pdeg_div, h6, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem mem_iInf4 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ iInfMonConstDep p K m v e g)
    (hP : ∀ a ∈ P.support, wdeg p 1 a = γ) (hP' : ∀ a ∈ P'.support, wdeg p 1 a ≠ γ) : P ∈ iInfMonConstDep p K m v e g := by
  refine mem_iInf_iff_sigGen.2 fun I => mem_restrictSupport_iff_mem.2 fun b hb => mem_restrictSupport_iff_mem.1 (mem_iInf_iff_sigGen.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigGenPtConstDep p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := wdeg_one_eq_weight_oneEq_mul_div hb
    obtain ⟨a', ha', hd'⟩ := wdeg_one_eq_weight_oneEq_mul_div hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem ne_zero_and_mem_and_mem_wtEq (h : P ∈ fn163 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ fn163 p K m r l T s ∧ P₁ ∈ wtEq p _ K 1 γ := by
  classical
  obtain ⟨hd, fn94⟩ := mem_iInf_mul_sub.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * varWt p v) (wdeg p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if wdeg p 1 a = wdeg p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, wdeg p 1 a = wdeg p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h11 : ∀ a ∈ (P - P₁).support, wdeg p 1 a ≠ wdeg p 1 a₀ := fun a ha h8 => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left h8, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, wdeg p 1 a₀, fun hz => ?_, mem_iInf_mul_sub.2 ⟨fun i => ?_, fun v e he h9 => ?_⟩,
    mem_wtEq_dep_iff.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact mem_wtLE_dep_iff.2 fun a ha => mem_wtLE_dep_iff.1 (hd i) a (hsupp a ha).2
  · refine mem_iInf4 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h11
    rw [add_sub_cancel]
    exact fn94 v e he h9

theorem mul_mem_spanAbs_add2 (h : P ∈ spanAbsExistsMemExists p K m r l T s δ) (h' : P' ∈ spanAbsExistsMemExists p K m r l T' s δ') :
    P * P' ∈ spanAbsExistsMemExists p K m r l (T + T') s (δ + δ') := by
  have hmul : spanAbsExistsMemExists p K m r l T s δ * spanAbsExistsMemExists p K m r l T' s δ' ≤ spanAbsExistsMemExists p K m r l (T + T') s (δ + δ') := by
    rw [spanAbsExistsMemExists, spanAbsExistsMemExists, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mul_mem_add2 hQ hQ', A * A', mul_mem_wtLE_dep_add hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem pow_mem_spanAbs_mul (h : P ∈ spanAbsExistsMemExists p K m r l T s δ) (k : ℕ) : P ^ k ∈ spanAbsExistsMemExists p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, one_alg_constDep_add, 1, one_alg_mem_wtLE_zero, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mul_mem_spanAbs_add2 ih h

theorem spanAbs_le_spanAbs4 (h : fn163 p K m r l T s ≤ fn163 p K m r l T' s') (hδ : δ ≤ δ') :
    spanAbsExistsMemExists p K m r l T s δ ≤ spanAbsExistsMemExists p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, wtLE2 hA hδ, rfl⟩

end CoreLib.JetTheory.Jet

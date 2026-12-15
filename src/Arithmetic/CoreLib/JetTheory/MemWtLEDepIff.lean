module
public import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
public import Support.NSAux.NSAddOnePow.VerschiebungEqPow

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem zero_lt13 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem wdeg_single_eq_mul_one_mul_varWt (ω : ι → ℝ) (v : VarT dep) (k : ℕ) :
    wdeg p ω (Finsupp.single v k) = k * (ω v.1.1 * varWt p v) := by
  rw [wdeg, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem wdeg_zero_mon_dep_eq_zero (ω : ι → ℝ) : wdeg p ω (0 : Mon dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem wdeg_eq_sum_mem2 (ω : ι → ℝ) (a : Mon dep) :
    wdeg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * varWt p v) := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem wdeg_eq_gt_add_eq_wdeg_add2 (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    wdeg p (fun l => ω₁ l + ω₂ l) a = wdeg p ω₁ a + wdeg p ω₂ a := by
  simp only [wdeg_eq_sum_mem2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem pdeg_zero_mon_dep_eq_zero [DecidableEq ι] (l : ι) : pdeg p (0 : Mon dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem pdeg_add_eq_pdeg_add_pdeg [DecidableEq ι] (a b : Mon dep) (l : ι) : pdeg p (a + b) l = pdeg p a l + pdeg p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem pdeg_single_one_eq_one_eq_pow [DecidableEq ι] (v : VarT dep) (k : ℕ) (l : ι) :
    pdeg p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [pdeg, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem zero_lt_varWt (v : VarT dep) : 0 < varWt p v := by
  exact div_pos (pow_pos zero_lt13 _) (pow_pos zero_lt13 _)
theorem varWt_le_one (v : VarT dep) : varWt p v ≤ 1 := by
  rw [varWt, div_le_one (pow_pos zero_lt13 _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem wdeg_add_eq_wdeg_add_wdeg (ω : ι → ℝ) (a b : Mon dep) : wdeg p ω (a + b) = wdeg p ω a + wdeg p ω b := map_add _ _ _
theorem zero_le36 {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : Mon dep) : 0 ≤ wdeg p ω a := by
  rw [wdeg_eq_sum_mem2]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (zero_lt_varWt v).le)
theorem wdeg_le_wdeg2 {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : Mon dep) : wdeg p ω a ≤ wdeg p ω' a := by
  rw [wdeg_eq_sum_mem2, wdeg_eq_sum_mem2]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (zero_lt_varWt v).le) (Nat.cast_nonneg _)
theorem wdeg_eq_sum_pdeg_div [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : Mon dep) :
    wdeg p ω a = ∑ l, ω l * ((pdeg p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg_zero_mon_dep_eq_zero, pdeg_zero_mon_dep_eq_zero]
  | add a b ha hb =>
    rw [wdeg_add_eq_wdeg_add_wdeg, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pdeg_add_eq_pdeg_add_pdeg]; push_cast; ring
  | single v k =>
    rw [wdeg_single_eq_mul_one_mul_varWt, Finset.sum_eq_single v.1.1]
    · rw [pdeg_single_one_eq_one_eq_pow, ite_eq_left rfl, varWt]; push_cast; ring
    · intro l _ hl
      rw [pdeg_single_one_eq_one_eq_pow, ite_eq_right hl.symm]; simp
    · simp
theorem mon_dep_abs_wdeg [Finite ι] (γ : ℝ) : {a : Mon dep | wdeg p 1 a ≤ γ}.Finite := by
  classical
  let b : Mon dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / varWt p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : wdeg p 1 a = wdeg p 1 (a.erase v) + wdeg p 1 (Finsupp.single v (a v)) := by
    rw [← wdeg_add_eq_wdeg_add_wdeg, Finsupp.erase_add_single]
  have h6 : 0 ≤ wdeg p 1 (a.erase v) := zero_le36 (fun _ => zero_le_one) _
  have fn94 : (a v : ℝ) * varWt p v ≤ γ := by
    have ha' : wdeg p 1 a ≤ γ := ha
    rw [hsplit, wdeg_single_eq_mul_one_mul_varWt, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / varWt p v⌉₊ : ℕ) := ((le_div_iff₀ (zero_lt_varWt v)).2 fn94).trans (Nat.le_ceil _)
  exact_mod_cast hceil

section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : Alg K dep}

theorem mem_wtLE_dep_iff : Q ∈ wtLE p dep K ω γ ↔ ∀ a ∈ Q.support, wdeg p ω a ≤ γ := Iff.rfl
theorem mem_wtLT_dep_iff : Q ∈ wtLT p dep K ω γ ↔ ∀ a ∈ Q.support, wdeg p ω a < γ := Iff.rfl
theorem mem_wtGE_dep_iff : Q ∈ wtGE p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ wdeg p ω a := Iff.rfl
theorem mem_wtGT_dep_iff : Q ∈ wtGT p dep K ω γ ↔ ∀ a ∈ Q.support, γ < wdeg p ω a := Iff.rfl
theorem mem_wtEq_dep_iff : Q ∈ wtEq p dep K ω γ ↔ ∀ a ∈ Q.support, wdeg p ω a = γ := Iff.rfl

theorem eq_add2 {a : Mon dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem mul_mem_wtLE_dep_add (h : Q ∈ wtLE p dep K ω γ) (h' : R ∈ wtLE p dep K ω γ') : Q * R ∈ wtLE p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := eq_add2 ha
  exact (wdeg_add_eq_wdeg_add_wdeg ω b c).trans_le (add_le_add (mem_wtLE_dep_iff.1 h b hb) (mem_wtLE_dep_iff.1 h' c hc))
theorem mul_mem_wtLT_dep (h : Q ∈ wtLE p dep K ω γ) (h' : R ∈ wtLT p dep K ω γ') : Q * R ∈ wtLT p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := eq_add2 ha
  exact (wdeg_add_eq_wdeg_add_wdeg ω b c).trans_lt (add_lt_add_of_le_of_lt (mem_wtLE_dep_iff.1 h b hb) (mem_wtLT_dep_iff.1 h' c hc))
theorem mul_mem_wtGE_dep (h : Q ∈ wtGE p dep K ω γ) (h' : R ∈ wtGE p dep K ω γ') : Q * R ∈ wtGE p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := eq_add2 ha
  exact (add_le_add (mem_wtGE_dep_iff.1 h b hb) (mem_wtGE_dep_iff.1 h' c hc)).trans_eq (wdeg_add_eq_wdeg_add_wdeg ω b c).symm
theorem mul_mem_wtGT_dep (h : Q ∈ wtGT p dep K ω γ) (h' : R ∈ wtGE p dep K ω γ') : Q * R ∈ wtGT p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := eq_add2 ha
  exact (add_lt_add_of_lt_of_le (mem_wtGT_dep_iff.1 h b hb) (mem_wtGE_dep_iff.1 h' c hc)).trans_eq (wdeg_add_eq_wdeg_add_wdeg ω b c).symm
theorem mul_mem_wtEq_dep (h : Q ∈ wtEq p dep K ω γ) (h' : R ∈ wtEq p dep K ω γ') : Q * R ∈ wtEq p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := eq_add2 ha
  exact (wdeg_add_eq_wdeg_add_wdeg ω b c).trans (congrArg₂ (· + ·) (mem_wtEq_dep_iff.1 h b hb) (mem_wtEq_dep_iff.1 h' c hc))

omit [Fact p.Prime] in
private theorem wdeg_eq_zero {a : Mon dep} (ha : a ∈ (1 : Alg K dep).support) : wdeg p ω a = 0 := by
  rw [← C_1] at ha
  rw [NSAux32.NSAevalEqGt3.eq_zero20 ha, wdeg_zero_mon_dep_eq_zero]

theorem pow_mem_wtLE_dep (h : Q ∈ wtLE p dep K ω γ) (k : ℕ) : Q ^ k ∈ wtLE p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_wtLE_dep_iff.2 fun a ha => (wdeg_eq_zero ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_wtLE_dep_add ih h
theorem pow_mem_wtGE_dep (h : Q ∈ wtGE p dep K ω γ) (k : ℕ) : Q ^ k ∈ wtGE p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_wtGE_dep_iff.2 fun a ha => (wdeg_eq_zero ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_wtGE_dep ih h
theorem pow_mem_wtEq_dep_mul (h : Q ∈ wtEq p dep K ω γ) (k : ℕ) : Q ^ k ∈ wtEq p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_wtEq_dep_iff.2 fun a ha => wdeg_eq_zero ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_wtEq_dep ih h

variable [Fintype ι] [DecidableEq ι]

private theorem wdeg_eq_wdeg_sub {I a : Mon dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, wdeg p ω a = wdeg p ω b - wdeg p ω I := by
  obtain ⟨b, hb, e⟩ := pdeg_eq_pdeg_add2 ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [wdeg_eq_sum_pdeg_div, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem wdeg_le_wdeg (hω : ∀ l, 0 ≤ ω l) {y : WittPt p ι K} {a : Mon dep} (ha : a ∈ (translate dep K y Q).support) :
    ∃ b ∈ Q.support, wdeg p ω a ≤ wdeg p ω b := by
  obtain ⟨b, hb, e, -⟩ := pdeg_pdeg_mem ha
  refine ⟨b, hb, ?_⟩
  rw [wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (pdeg p a l : ℝ) ≤ pdeg p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := zero_lt13
  gcongr

private theorem wdeg_eq_wdeg {y : WittPt p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : Mon dep}
    (ha : a ∈ (translate dep K y Q).support) : ∃ b ∈ Q.support, wdeg p ω a = wdeg p ω b := by
  obtain ⟨b, hb, -, e⟩ := pdeg_pdeg_mem ha
  refine ⟨b, hb, ?_⟩
  rw [wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem mem_wtLE_dep_sub (I : Mon dep) (h : Q ∈ wtLE p dep K ω γ) : D p K I Q ∈ wtLE p dep K ω (γ - wdeg p ω I) := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := wdeg_eq_wdeg_sub ha ω
  linarith [mem_wtLE_dep_iff.1 h b hb]
theorem mem_wtEq_dep_sub (I : Mon dep) (h : Q ∈ wtEq p dep K ω γ) : D p K I Q ∈ wtEq p dep K ω (γ - wdeg p ω I) := by
  refine mem_wtEq_dep_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := wdeg_eq_wdeg_sub ha ω
  rw [e, mem_wtEq_dep_iff.1 h b hb]
theorem translate_dep_mem_wtLT (hω : ∀ l, 0 ≤ ω l) (y : WittPt p ι K) (h : Q ∈ wtLT p dep K ω γ) : translate dep K y Q ∈ wtLT p dep K ω γ := by
  refine mem_wtLT_dep_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := wdeg_le_wdeg hω ha
  exact e.trans_lt (mem_wtLT_dep_iff.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_vanishAt_dep_iff {y : WittPt p ι K} : Q ∈ vanishAt dep K y ω γ ↔ translate dep K y Q ∈ wtGT p dep K ω γ := Iff.rfl

theorem dep_eq_zero {y : WittPt p ι K} :
    Q ∈ vanishAt dep K y ω γ ↔ ∀ I : Mon dep, wdeg p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [mem_vanishAt_dep_iff, mem_wtGT_dep_iff]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, translate_dep_coeff_eq, ← not_le, not_imp_not]
theorem vanishAt_dep_zero_wittPt : vanishAt dep K (0 : WittPt p ι K) ω γ = wtGT p dep K ω γ := by
  ext Q
  rw [mem_vanishAt_dep_iff, translate_dep_zero_wittPt, AlgHom.id_apply]
theorem mul_mem_vanishAt_dep (hω : ∀ l, 0 ≤ ω l) {y : WittPt p ι K} (h : Q ∈ vanishAt dep K y ω γ) (R : Alg K dep) :
    Q * R ∈ vanishAt dep K y ω γ := by
  rw [mem_vanishAt_dep_iff, map_mul, ← add_zero γ]
  exact mul_mem_wtGT_dep (mem_vanishAt_dep_iff.1 h) (mem_wtGE_dep_iff.2 fun a _ => zero_le36 hω a)
theorem mem_vanishAt_dep_sub {y : WittPt p ι K} (I : Mon dep) (h : Q ∈ vanishAt dep K y ω γ) :
    D p K I Q ∈ vanishAt dep K y ω (γ - wdeg p ω I) := by
  rw [mem_vanishAt_dep_iff, translate_dep_eq_translate_dep]
  refine mem_wtGT_dep_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := wdeg_eq_wdeg_sub ha ω
  linarith [mem_wtGT_dep_iff.1 (mem_vanishAt_dep_iff.1 h) b hb]

private theorem vanishAt_dep_le_vanishAt {y y' : WittPt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    vanishAt dep K y ω γ ≤ vanishAt dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : WittPt p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : translate dep K y' = translate dep K (δ + y) := by
    refine translate_dep_eq_translate fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [mem_vanishAt_dep_iff, hδ, translate_dep_add_eq]
  refine mem_wtGT_dep_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := wdeg_eq_wdeg (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (mem_wtGT_dep_iff.1 (mem_vanishAt_dep_iff.1 hQ) b hb).trans_eq e.symm

theorem vanishAt_dep_eq_vanishAt {y y' : WittPt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    vanishAt dep K y ω γ = vanishAt dep K y' ω γ := by
  exact le_antisymm (vanishAt_dep_le_vanishAt h) (vanishAt_dep_le_vanishAt fun l hl => (h l hl).symm)
theorem mem_vanishAt_dep {y : WittPt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ vanishAt dep K y ω (γ + γ')) (h' : Q ∈ wtLT p dep K ω₂ γ') : Q ∈ vanishAt dep K y ω₁ γ := by
  refine mem_vanishAt_dep_iff.2 (mem_wtGT_dep_iff.2 fun a ha => ?_)
  have h1 : γ + γ' < wdeg p ω a := mem_wtGT_dep_iff.1 (mem_vanishAt_dep_iff.1 h) a ha
  have h2 : wdeg p ω₂ a < γ' := mem_wtLT_dep_iff.1 (translate_dep_mem_wtLT h₂ y h') a ha
  have h3 : wdeg p ω a ≤ wdeg p ω₁ a + wdeg p ω₂ a := (wdeg_le_wdeg2 hω a).trans_eq (wdeg_eq_gt_add_eq_wdeg_add2 ω₁ ω₂ a)
  linarith

variable (p) in
def oneMemPow (n : ℕ) (T : Finset ι) (v : VarT dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem weight_oneMem_mul_eq {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mon dep) :
    (Finsupp.weight (oneMemPow p n T) a : ℝ) * p = wdeg p (indWt T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg_zero_mon_dep_eq_zero]
  | add a b ha hb => rw [map_add, wdeg_add_eq_wdeg_add_wdeg, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := zero_lt13.ne'
    rw [Finsupp.weight_single, wdeg_single_eq_mul_one_mul_varWt, oneMemPow, indWt, varWt, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def eq59 (n : ℕ) (T : Finset ι) : NSAux32.RFiltration (Alg K dep) := NSAux32.eqCarrierEqAbsMem K fun v => (oneMemPow p n T v : ℤ)

variable (dep K) in
def eqEqCarrierVarT (n : ℕ) (T : Finset ι) (y : WittPt p ι K) : NSAux32.RFiltration (Alg K dep) where
  F x := ((NSAux32.eqCarrierEqAbsMem K fun v : VarT dep => -(oneMemPow p n T v : ℤ)).F x).comap (translate dep K y : Alg K dep →+* Alg K dep).toAddMonoidHom
  one := by simpa using (NSAux32.eqCarrierEqAbsMem K fun v : VarT dep => -(oneMemPow p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (NSAux32.eqCarrierEqAbsMem K fun v : VarT dep => -(oneMemPow p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem genPt_dep_coeff_eq_dep (l : ι) {j : ℕ} (hj : j < dep l) :
    (genPt p dep K l).coeff j = X (⟨(l, j), hj⟩ : VarT dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem oneMem_varT_dep_eq (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (oneMemPow p n T (⟨(l, j), hj⟩ : VarT dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [oneMemPow, hl, pow_add, mul_comm]
  · simp [oneMemPow, hl]

theorem leCoeff_dep_mem_pow {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eq59 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (genPt p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [genPt_dep_coeff_eq_dep l hj, ← oneMem_varT_dep_eq n T l hj]
    exact NSAux32.mem_eqCarrier (fun v => (oneMemPow p n T v : ℤ)) _
  · have h0 : (genPt p dep K l).coeff j = 0 := by simp [genPt, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem translate_dep_genPt_dep (y : WittPt p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    translate dep K y ((genPt p dep K l - WittPt.map (C : K →+* Alg K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : VarT dep) := by
  have hC : WittVector.map (translate dep K y : Alg K dep →+* Alg K dep) (WittPt.map (C : K →+* Alg K dep) y l) =
      WittPt.map (C : K →+* Alg K dep) y l := by
    ext1 i
    simp only [WittPt.map, WittVector.map_coeff]
    exact (translate dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (translate dep K y : Alg K dep →+* Alg K dep) (genPt p dep K l)) =
      WittVector.truncate (dep l) (WittPt.map (C : K →+* Alg K dep) y l + genPt p dep K l) :=
    truncate_dep_map_dep (WittPt.map (C : K →+* Alg K dep) y + genPt p dep K) l
  have h6 : WittVector.truncate (dep l) (WittVector.map (translate dep K y : Alg K dep →+* Alg K dep)
      (genPt p dep K l - WittPt.map (C : K →+* Alg K dep) y l)) = WittVector.truncate (dep l) (genPt p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h6
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, genPt_dep_coeff_eq_dep l hj] at hj'
  exact hj'

theorem leCoeff_eqEq_dep_mem {n : ℕ} (T : Finset ι) (y : WittPt p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (genPt p dep K l - WittPt.map (C : K →+* Alg K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(oneMemPow p n T (⟨(l, j), hj⟩ : VarT dep) : ℤ) := by
    rw [oneMem_varT_dep_eq]
    split_ifs <;> ring
  have hX := NSAux32.mem_eqCarrier (R := K) (fun v : VarT dep => -(oneMemPow p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change translate dep K y _ ∈ (NSAux32.eqCarrierEqAbsMem K fun v : VarT dep => -(oneMemPow p n T v : ℤ)).F _
  rw [translate_dep_genPt_dep y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem weight_varT_eq_gt_one (g : ι → ℤ) (a : Mon dep) :
    Finsupp.weight (fun v : VarT dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (pdeg p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [pdeg_zero_mon_dep_eq_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pdeg_add_eq_pdeg_add_pdeg]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [pdeg_single_one_eq_one_eq_pow, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [pdeg_single_one_eq_one_eq_pow, ite_eq_right hl.symm]; simp
    · simp

theorem dep_mem {S : Type} [CommRing S] [Algebra K S] (Φ : NSAux32.RFiltration S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittPt p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (pdeg p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.aeval_mem3 hm hK (fun v : VarT dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [weight_varT_eq_gt_one]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem finite_truncJets_dep (N : ℝ) : Module.Finite K (TruncJets p dep K N) := by
  have hfin : {a : Mon dep | wdeg p 1 a < N}.Finite :=
    (mon_dep_abs_wdeg (p := p) N).subset fun a (ha : wdeg p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : Mon dep | wdeg p 1 a < N})

instance (N : ℝ) : Module.Finite K (TruncJets p dep K N) := finite_truncJets_dep N

variable (p dep K) in
def mapTruncJetsDep (N : ℝ) (b : Submodule K (TruncDual p dep K N)) : Submodule K (Alg K dep) :=
  b.dualCoannihilator.map (TruncJets p dep K N).subtype

theorem mapTrunc_dep_annih_dep (M : Submodule K (Alg K dep)) : mapTruncJetsDep p dep K N (annih p dep K N M) = M ⊓ TruncJets p dep K N := by
  rw [mapTruncJetsDep, annih, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem mapTrunc_dep_eq_mapTrunc (a b : Submodule K (TruncDual p dep K N)) : mapTruncJetsDep p dep K N (a ⊔ b) = mapTruncJetsDep p dep K N a ⊓ mapTruncJetsDep p dep K N b := by
  rw [mapTruncJetsDep, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (TruncJets p dep K N).injective_subtype]
  rfl

private theorem dualCoannihilator_eq_dualCoannihilator {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem mapTrunc_dep_eq_mapTrunc_dep_mapTrunc_dep (a b : Submodule K (TruncDual p dep K N)) : mapTruncJetsDep p dep K N (a ⊓ b) = mapTruncJetsDep p dep K N a ⊔ mapTruncJetsDep p dep K N b := by
  rw [mapTruncJetsDep, dualCoannihilator_eq_dualCoannihilator, Submodule.map_sup]
  rfl
theorem le_iff_mapTrunc_dep {a b : Submodule K (TruncDual p dep K N)} : a ≤ b ↔ mapTruncJetsDep p dep K N b ≤ mapTruncJetsDep p dep K N a := by
  rw [mapTruncJetsDep, mapTruncJetsDep, Submodule.map_le_map_iff_of_injective (TruncJets p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem finite_mapTrunc_dep (b : Submodule K (TruncDual p dep K N)) : Module.Finite K (mapTruncJetsDep p dep K N b) :=
  Module.Finite.map _ _

private theorem finrank_add_finrank_mapTrunc (b : Submodule K (TruncDual p dep K N)) :
    Module.finrank K b + Module.finrank K (mapTruncJetsDep p dep K N b) = Module.finrank K (TruncJets p dep K N) := by
  rw [mapTruncJetsDep, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrank_add_finrank_le {a b : Submodule K (TruncDual p dep K N)} {M : Submodule K (Alg K dep)} (hb : M ≤ mapTruncJetsDep p dep K N b)
    (ha : Disjoint M (mapTruncJetsDep p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_mapTrunc_dep b
  have := finite_mapTrunc_dep (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ mapTruncJetsDep p dep K N (a ⊔ b) ≤ mapTruncJetsDep p dep K N b := sup_le hb (le_iff_mapTrunc_dep.1 le_sup_right)
  have hdis : M ⊓ mapTruncJetsDep p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (le_iff_mapTrunc_dep.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (mapTruncJetsDep p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_add_finrank_mapTrunc b
  have h4 := finrank_add_finrank_mapTrunc (a ⊔ b)
  omega

private theorem mem_wtGT_one_iff [DecidableEq ι] (γ : ℝ) : ∃ (w : VarT dep → ℕ) (s : ℕ),
    ∀ Q : Alg K dep, Q ∈ wtGT p dep K 1 γ ↔ NSAux32.MemSupportLe w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have h6 : indWt (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨oneMemPow p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := weight_oneMem_mul_eq (p := p) hn Finset.univ a
  rw [h6] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ zero_lt13, hw,
    mul_lt_mul_iff_left₀ (pow_pos zero_lt13 n)]
  rfl

theorem mem_vanishAt_dep_one [DecidableEq ι] {y : WittPt p ι K} {F Q : Alg K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ vanishAt dep K y 1 γ) : Q ∈ vanishAt dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := mem_wtGT_one_iff (p := p) (dep := dep) (K := K) γ
  rw [mem_vanishAt_dep_iff, hw] at h ⊢
  rw [map_mul] at h
  refine h.aux164 ?_
  have hc : constantCoeff (translate dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, translate_dep_coeff_eq, zero_eq8, Module.End.one_apply]
  rwa [hc]
end field

end CoreLib.JetTheory.Jet

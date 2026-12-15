import Arithmetic.ExplicitBounds.NSAux.EqInlSub
import Arithmetic.CoreLib.JetTheory.DepMemVanishAtIntPt
import Arithmetic.ExplicitBounds.NSAux.AbsInrLe

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open scoped BigOperators
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term)

private theorem weight_eq_gt_sub_eq_sub {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← NSAux32.weight_eq_eq_weight]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem weight_eq_gt_mul_eq_mul_weight {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← NSAux32.weight_eq_eq_weight]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem mem_eqCarrier_eq_gt_sub_zero {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (NSAux32.eqCarrierEqAbsMem K fun v => -(w v : ℤ)).F 0 :=
  NSAux32.mem_eqCarrier_iff_mem_support_weight_le.2 fun a _ => by rw [weight_eq_gt_sub_eq_sub]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem wdeg_eq_gt_add_eq_wdeg_add2 (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    wdeg p (fun l => ω₁ l + ω₂ l) a = wdeg p ω₁ a + wdeg p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wdeg]
  | add a b ha hb => rw [wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, wdeg_add_eq_wdeg_add_wdeg, ha, hb]; ring
  | single v c => simp only [wdeg, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem monomial_mem_mul {S : Type} [CommRing S] [Algebra K S] (Φ : NSAux32.RFiltration S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : VarT dep → ℤ) (z : WittPt p ι S)
    (hz : ∀ v : VarT dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : Mon dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  NSAux32.RFiltration.aeval_mem4 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem wdeg_indWt_eq_weight (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mon dep) :
    wdeg p (indWt T) a = Finsupp.weight (oneMemPow p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', weight_oneMem_mul_eq hn T a, mul_div_cancel_right₀ _ hp]

private theorem mem_wtGE_dep_indWt (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : Alg K dep}
    (h : P ∈ (NSAux32.eqCarrierEqAbsMem K fun v => -(oneMemPow p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ wtGE p dep K (indWt T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  mem_wtGE_dep_iff.2 fun b hb => by
    have hb' := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h b hb
    rw [weight_eq_gt_sub_eq_sub, neg_le_neg_iff] at hb'
    rw [wdeg_indWt_eq_weight hn]
    gcongr
    exact_mod_cast hb'

end degrees

section Sec152
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem genPt_fbar_coeff_eq (l : τ) {j : ℕ} (hj : j < dep l) :
    (genPt p dep (ModP.Fbar p) l).coeff j = X (⟨(l, j), hj⟩ : VarT dep) := by
  simp [genPt, hj]
  rfl

private theorem genPt_dep_fbar_coeff (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (genPt p dep (ModP.Fbar p) l).coeff j = 0 := by
  simp [genPt, not_lt.2 hj]

variable [DecidableEq τ]

private theorem monotone_eqEq_dep (T : Finset τ) (y : WittPt p τ (ModP.Fbar p)) :
    Monotone (eqEqCarrierVarT dep (ModP.Fbar p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (NSAux32.monotone_eqCarrier4 _ h (AddSubgroup.mem_comap.1 hP))

private theorem mem_eqEq_dep_fbar (T : Finset τ) (y : WittPt p τ (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) dep) : P ∈ (eqEqCarrierVarT dep (ModP.Fbar p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_eqCarrier_eq_gt_sub_zero _ _)

variable [Fintype τ]

private theorem leCoeff_dep_fbar_univ (l : τ) (hl : dep l = n) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (eq59 p dep (ModP.Fbar p) n Finset.univ) 1 m (genPt p dep (ModP.Fbar p) l) := by
  simpa [hl] using leCoeff_dep_mem_pow (p := p) (K := ModP.Fbar p) (dep := dep) (n := n) .univ l m

private theorem leCoeff_eqCarrier_varT_eq_gt (l : τ) (hl : dep l = n) (m : ℕ) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem (ModP.Fbar p) fun v : VarT dep => -(oneMemPow p n Finset.univ v : ℤ)) (-1) m
      (genPt p dep (ModP.Fbar p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [genPt_fbar_coeff_eq p l hj, show -1 * (p : ℤ) ^ j = -(oneMemPow p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [oneMemPow, hl]]
    exact NSAux32.mem_eqCarrier _ _
  · rw [genPt_dep_fbar_coeff p l (not_lt.1 hj)]; exact zero_mem _

end Sec152

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def variableDefFinset : Bool × κ → ℕ := fun _ => n

variable (κ) in
def filterEqGtOneEq : Finset (Bool × κ) := Finset.univ.filter fun field31 => field31.1 = false

variable (κ) in
def filterEqGt3 : Finset (Bool × κ) := Finset.univ.filter fun field31 => field31.1 = true

variable (φ n s) in
def fieldOneAeval (ρ : κ → MvPolynomial ι ℤ) :
    WittPt p (Bool × κ) (Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) := fun field31 =>
  if field31.1 then aeval (fun m => genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) (.inl m)) (ρ field31.2) -
      genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) (.inr (.inl field31.2))
  else genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) (.inr (.inl field31.2))

private theorem fieldOne_one_coeff_one (ρ : κ → MvPolynomial ι ℤ)
    (v : VarT (variableDefFinset κ n)) :
    (fieldOneAeval φ n s p ρ v.1.1).coeff v.1.2 ∈
      (NSAux32.eqCarrierEqAbsMem (ModP.Fbar p) fun w : VarT (absInrInl ι κ φ n s) =>
        -(oneMemPow p n (filterEqGt2 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(oneMemPow p n (filterEqGtOneEq κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < absInrInl ι κ φ n s (.inr (.inl c)) := hj
    have hw : (oneMemPow p n (filterEqGtOneEq κ) ⟨((false, c), j), hj⟩ : ℤ) =
        oneMemPow p n (filterEqGt2 (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ filterEqGtOneEq κ := by simp [filterEqGtOneEq]
      have h2 : (.inr (.inl c) : Struct16 ι κ φ s) ∈ filterEqGt2 κ := by simp [filterEqGt2]
      simp only [oneMemPow, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (fieldOneAeval φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      genPt_fbar_coeff_eq p _ hj']
    exact NSAux32.mem_eqCarrier _ _
  · rw [show (oneMemPow p n (filterEqGtOneEq κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [oneMemPow, filterEqGtOneEq]]
    exact mem_eqCarrier_eq_gt_sub_zero _ _

private theorem fieldOne_one_coeff_one_mem_eqEq_absInr (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (cardFin ι n s k + 1)) (v : VarT (variableDefFinset κ n)) :
    (fieldOneAeval φ n s p ρ v.1.1).coeff v.1.2 ∈
      (eqEqCarrierVarT (absInrInl ι κ φ n s) (ModP.Fbar p) n (filterEqGtAbsInr κ i)
        (intPt p _ (absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(oneMemPow p n (filterEqGt3 κ) v : ℤ)) := by
  let y := intPt p (ModP.Fbar p) (absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (oneMemPow p n (filterEqGt3 κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [oneMemPow, filterEqGt3]]
    exact mem_eqEq_dep_fbar p _ _ _
  let h6 := WittPt.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) y
  have hU : ∀ l ∈ filterEqGtAbsInr κ i, absInrInl ι κ φ n s l = n →
      NSAux32.LeCoeffMemMulPow (eqEqCarrierVarT (absInrInl ι κ φ n s) (ModP.Fbar p) n (filterEqGtAbsInr κ i) y) (-1) (n - 1)
        (genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) l - h6 l) := fun l hl hd => by
    exact (leCoeff_eqEq_dep_mem (p := p) (K := ModP.Fbar p) (dep := absInrInl ι κ φ n s) (n := n)
      (filterEqGtAbsInr κ i) y l (m := n - 1) (by rw [hd]; omega)).aux409 (by simp [hl, hd])
  have h8 : ∀ l, h6 l = ((absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have h9 : aeval (fun m => h6 (.inl m)) (ρ c) = h6 (.inr (.inl c)) := by
    rw [show (fun m => h6 (.inl m)) = intPt p _ fun m =>
      absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => h8 (.inl m), FactPrimeLtImp.aeval_intPt_eq_eval, h8]
    rfl
  have hsub := FactPrimeLtImp.leCoeff_aeval_sub_aeval (monotone_eqEq_dep p (filterEqGtAbsInr κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => h6 (.inl m))
    (u := fun m => genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) (.inl m))
    (fun m => by rw [h8]; exact FactPrimeLtImp.leCoeff_zero_wittVector _)
    (fun m => hU (.inl m) (by simp [filterEqGtAbsInr]) rfl) (ρ c)
  have he : fieldOneAeval φ n s p ρ (true, c) = (aeval (fun m => genPt p (absInrInl ι κ φ n s)
      (ModP.Fbar p) (.inl m)) (ρ c) - aeval (fun m => h6 (.inl m)) (ρ c)) +
      -(genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) (.inr (.inl c)) - h6 (.inr (.inl c))) := by
    rw [h9]; simp only [fieldOneAeval, ↓reduceIte]; ring
  rw [show -(oneMemPow p n (filterEqGt3 κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [oneMemPow, filterEqGt3, variableDefFinset], he]
  exact (hsub.add (hU _ (by simp [filterEqGtAbsInr]) rfl).sub6) j (by have : j < n := hj; omega)

variable (κ n) in
def genPtVariableDefFbar : WittPt p κ (Alg (ModP.Fbar p) (variableDefFinset κ n)) := fun c =>
  genPt p (variableDefFinset κ n) (ModP.Fbar p) (false, c) +
    genPt p (variableDefFinset κ n) (ModP.Fbar p) (true, c)

theorem weight_oneMem_univ_finset (B : Mon (fun _ : κ => n)) (a : Mon (variableDefFinset κ n))
    (ha : a ∈ (ev (ModP.Fbar p) (fun _ : κ => n) (genPtVariableDefFbar κ n p) (monomial B 1)).support) :
    Finsupp.weight (oneMemPow p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (oneMemPow p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := monomial_mem_mul (eq59 p (variableDefFinset κ n) (ModP.Fbar p) n .univ)
      (NSAux32.mem_eqCarrier_zero3 _) (fun v => (oneMemPow p n .univ v : ℤ)) (genPtVariableDefFbar κ n p) (fun v => by
        rw [show (oneMemPow p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [oneMemPow]]
        exact ((leCoeff_dep_fbar_univ p (dep := variableDefFinset κ n) (false, v.1.1) rfl v.1.2).add
          (leCoeff_dep_fbar_univ p (dep := variableDefFinset κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
    rw [NSAux32.weight_eq_eq_weight, NSAux32.weight_eq_eq_weight] at h2
    exact_mod_cast h2
  · have h := monomial_mem_mul
      (NSAux32.eqCarrierEqAbsMem (ModP.Fbar p) fun v : VarT (variableDefFinset κ n) => -(oneMemPow p n .univ v : ℤ))
      (NSAux32.mem_eqCarrier_zero3 _) (fun v => -(oneMemPow p n .univ v : ℤ)) (genPtVariableDefFbar κ n p) (fun v => by
        rw [show -(oneMemPow p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [oneMemPow]]
        exact ((leCoeff_eqCarrier_varT_eq_gt p (dep := variableDefFinset κ n) (false, v.1.1) rfl v.1.2).add
          (leCoeff_eqCarrier_varT_eq_gt p (dep := variableDefFinset κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h a ha
    rw [weight_eq_gt_sub_eq_sub, weight_eq_gt_sub_eq_sub, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem fbar_variableDef_fieldOne_fbar (ρ : κ → MvPolynomial ι ℤ) (B : Mon (fun _ : κ => n)) :
    ev (ModP.Fbar p) (variableDefFinset κ n) (fieldOneAeval φ n s p ρ)
        (ev (ModP.Fbar p) (fun _ : κ => n) (genPtVariableDefFbar κ n p) (monomial B 1)) =
      renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (ev (ModP.Fbar p) (fun _ : κ => n)
        (fun c => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : Alg (ModP.Fbar p) (variableDefFinset κ n) →+* Alg (ModP.Fbar p) (absInrInl ι κ φ n s) :=
    (ev (ModP.Fbar p) (variableDefFinset κ n) (fieldOneAeval φ n s p ρ)).toRingHom
  let ε : Alg (ModP.Fbar p) (fun _ : ι => n) →+* Alg (ModP.Fbar p) (absInrInl ι κ φ n s) :=
    (renameInlOneEq (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (genPt p (fun _ : ι => n) (ModP.Fbar p) m) =
      genPt p (absInrInl ι κ φ n s) (ModP.Fbar p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, genPt_fbar_coeff_eq p (dep := fun _ : ι => n) m hjm,
        genPt_fbar_coeff_eq p (dep := absInrInl ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [genPt, hjm, ε, renameInlOneEq, absInrInl]
  have h6 : WittVector.truncate n (WittVector.map σ (genPtVariableDefFbar κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (genPt p (variableDefFinset κ n) (ModP.Fbar p) (b, c))) =
        WittVector.truncate n (fieldOneAeval φ n s p ρ (b, c)) := fun b =>
      truncate_dep_map_dep (dep := variableDefFinset κ n) (fieldOneAeval φ n s p ρ) (b, c)
    rw [FactPrimeLtImp.aeval_eq_aeval_eq_gt, funext hε, genPtVariableDefFbar, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [fieldOneAeval]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) h6
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem fbar_variableDef_fieldOne_monomial (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : Mon (variableDefFinset κ n)) :
    ev (ModP.Fbar p) (variableDefFinset κ n) (fieldOneAeval φ n s p ρ) (monomial a 1) ∈
      wtLE p (absInrInl ι κ φ n s) (ModP.Fbar p) (indWt .univ) (k * wdeg p (indWt .univ) a) := by
  have hm : Monotone (eq59 p (absInrInl ι κ φ n s) (ModP.Fbar p) n .univ).F :=
    NSAux32.monotone_eqCarrier4 _
  have hw : ∀ l : Struct16 ι κ φ s, absInrInl ι κ φ n s l = n → ∀ m, NSAux32.LeCoeffMemMulPow
      (eq59 p _ (ModP.Fbar p) n .univ) 1 m (genPt p _ (ModP.Fbar p) l) :=
    fun l hl m => leCoeff_dep_fbar_univ p l hl m
  have hsplit : ∀ field31 m, NSAux32.LeCoeffMemMulPow (eq59 p _ (ModP.Fbar p) n .univ) k m
      (fieldOneAeval φ n s p ρ field31) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := FactPrimeLtImp.leCoeff_mul_aeval hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change NSAux32.LeCoeffMemMulPow _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.aux409 (by ring)).add hy.sub6
  have h := monomial_mem_mul (eq59 p (absInrInl ι κ φ n s) (ModP.Fbar p) n .univ)
    (NSAux32.mem_eqCarrier_zero3 _)
    (fun v => (k : ℤ) * (oneMemPow p n .univ v : ℤ)) (fieldOneAeval φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (oneMemPow p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [oneMemPow, variableDefFinset]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [weight_eq_gt_mul_eq_mul_weight] at h
  refine mem_wtLE_dep_iff.2 fun b hb => ?_
  have h2 := NSAux32.mem_eqCarrier_iff_mem_support_weight_le.1 h b hb
  rw [NSAux32.weight_eq_eq_weight] at h2
  rw [wdeg_indWt_eq_weight (absInr_le hn), wdeg_indWt_eq_weight (dep := variableDefFinset κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem fbar_variableDef_fieldOne_monomial_one_mem_wtGE (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : Mon (variableDefFinset κ n)) :
    ev (ModP.Fbar p) (variableDefFinset κ n) (fieldOneAeval φ n s p ρ) (monomial a 1) ∈
      wtGE p (absInrInl ι κ φ n s) (ModP.Fbar p) (indWt (filterEqGt2 κ))
        (wdeg p (indWt (filterEqGtOneEq κ)) a) := by
  have h := monomial_mem_mul (K := ModP.Fbar p) _
    (NSAux32.mem_eqCarrier_zero3 _)
    _ (fieldOneAeval φ n s p ρ) (fieldOne_one_coeff_one p ρ) a
  rw [weight_eq_gt_sub_eq_sub] at h
  rw [wdeg_indWt_eq_weight (dep := variableDefFinset κ n) (fun _ => le_rfl)]
  exact mem_wtGE_dep_indWt (absInr_le hn) _ h

theorem translate_absInr_fbar_intPt (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (cardFin ι n s k + 1)) (a : Mon (variableDefFinset κ n)) :
    translate (absInrInl ι κ φ n s) (ModP.Fbar p)
             (intPt p _ (absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (ModP.Fbar p) (variableDefFinset κ n) (fieldOneAeval φ n s p ρ) (monomial a 1)) ∈
      wtGE p (absInrInl ι κ φ n s) (ModP.Fbar p) (indWt (filterEqGtAbsInr κ i))
        (wdeg p (indWt (filterEqGt3 κ)) a) := by
  have h := monomial_mem_mul (K := ModP.Fbar p) _ (fun _ => mem_eqEq_dep_fbar p _ _ _) _
    (fieldOneAeval φ n s p ρ)
    (fieldOne_one_coeff_one_mem_eqEq_absInr p hn z ρ u i g) a
  rw [weight_eq_gt_sub_eq_sub] at h
  rw [wdeg_indWt_eq_weight (dep := variableDefFinset κ n) (fun _ => le_rfl)]
  exact mem_wtGE_dep_indWt (absInr_le hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem mem_absAtom_foldrSup (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : Term (Arithmetic2.Constraint τ V)) (l : List (Term (Arithmetic2.Constraint τ
        V)))
    {q : TruncJets p dep (ModP.Fbar p) N} (h₀ : q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y x) :
    q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y (Term.foldrSupDef x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y x ⊓ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p dep N y (Term.foldrSupDef x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem mul_eq_sum_mem_filter_eq_gt {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem fintypeDecidable52 : FintypeDecidableImpFintypeCardLe3 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A x2 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (Struct16 ι κ φ s)) l, 0 ≤ indWt T l := fun T l => by
    unfold indWt; split_ifs <;> norm_num
  have h6 : ∀ v l, absEqZero (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ absInrInl ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (absInr_le hn l))
  rw [← fbar_variableDef_fieldOne_fbar p ρ B,
    mul_eq_sum_mem_filter_eq_gt _ _ A (fun a => eqZeroOneMul k s * N < wdeg p (indWt (filterEqGtOneEq κ)) a)]
  set G := ev (ModP.Fbar p) (fun _ : κ => n) (genPtVariableDefFbar κ n p) (monomial B 1)
  set σ := ev (ModP.Fbar p) (variableDefFinset κ n) (fieldOneAeval φ n s p ρ)
  have h8 : ∀ a ∈ G.support, wdeg p (indWt .univ) a = wdeg p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = indWt .univ from funext fun l => by simp [indWt],
      wdeg_indWt_eq_weight (dep := variableDefFinset κ n) (fun _ => le_rfl),
      wdeg_indWt_eq_weight (dep := fun _ : κ => n) (fun _ => le_rfl),
      weight_oneMem_univ_finset p B a ha]
  have h9 : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      TruncJets p (absInrInl ι κ φ n s) (ModP.Fbar p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := fbar_variableDef_fieldOne_monomial (φ := φ) (s := s) p hn hk ρ hρ a
      rw [h8 a (hS ha), show (indWt .univ : Struct16 ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [indWt]] at h1
      have h2 := mul_mem_wtLE_dep_add (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_wtLT_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => eqZeroOneMul k s * N < wdeg p (indWt (filterEqGtOneEq κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        vanishAt (absInrInl ι κ φ n s) (ModP.Fbar p) (intPt p _ (y' (.inl ())))
          (indWt (filterEqGt2 κ)) (eqZeroOneMul k s * N) := by
    refine hmono p _ (absEqZero (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => h6 _ l) subset_rfl ?_
    rw [show intPt p (ModP.Fbar p) (absEqZero (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [intPt, absEqZero], vanishAt_dep_zero_wittPt]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ wtGT p (absInrInl ι κ φ n s) (ModP.Fbar p)
        (indWt (filterEqGt2 κ)) (eqZeroOneMul k s * N) :=
      mem_wtGT_dep_iff.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (mem_wtGE_dep_iff.1 (fbar_variableDef_fieldOne_monomial_one_mem_wtGE (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mul_mem_wtGT_dep h1 (mem_wtGE_dep_iff.2 fun b _ => zero_le36 (hω _) b : A ∈ wtGE p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have h10 : ∀ g : ι → Fin (cardFin ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ eqZeroOneMul k s * N < wdeg p (indWt (filterEqGtOneEq κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        vanishAt (absInrInl ι κ φ n s) (ModP.Fbar p) (intPt p _ (y' (.inr (.inr (i, g)))))
          (indWt (filterEqGtAbsInr κ i)) (2 * eqZeroOneMul k s * N) := fun g => by
    refine hmono p _ (absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => h6 _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨x3, x4⟩ := Finset.mem_filter.1 ha
    have hsplit : wdeg p (indWt .univ) a =
        wdeg p (indWt (filterEqGtOneEq κ)) a + wdeg p (indWt (filterEqGt3 κ)) a := by
      rw [← wdeg_eq_gt_add_eq_wdeg_add2]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [indWt, filterEqGtOneEq, filterEqGt3]
    have hE : 2 * eqZeroOneMul k s * N < wdeg p (indWt (filterEqGt3 κ)) a := by
      have := h8 a x3; have := not_lt.1 x4; linarith
    have h1 : σ (monomial a 1) ∈ vanishAt (absInrInl ι κ φ n s) (ModP.Fbar p)
        (intPt p _ (absEqZero (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indWt (filterEqGtAbsInr κ i)) (2 * eqZeroOneMul k s * N) :=
      Submodule.mem_comap.2 (mem_wtGT_dep_iff.2 fun b hb =>
        hE.trans_le (mem_wtGE_dep_iff.1 (translate_absInr_fbar_intPt p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (mul_mem_vanishAt_dep (hω _) h1 A)
  refine ⟨add_mem (h9 _ (Finset.filter_subset _ _)) (h9 _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p (absInrInl ι κ φ n s) N y' (foldrSupAtomInrEqGt κ n i) ⊔
    Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p (absInrInl ι κ φ n s) N y' (atomInlFilterEq κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, h9 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h9 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine mem_absAtom_foldrSup p _ N y' _ _ (h10 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h10 g

end ExplicitBounds2.NSAux11

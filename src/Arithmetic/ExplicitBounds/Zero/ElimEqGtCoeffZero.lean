import Arithmetic.ExplicitBounds.Zero.MapEqMap

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4.FactPrimeField4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def elimEqGtCoeffZero {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : WittPt p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def genPtInlDef (K σ : Type) [Field K] (r' r : ℕ) :
    WittPt p (σ ⊕ Fin r) (Alg K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => genPt p _ K (.inl l)

def genPtInrDef (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (Alg K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => genPt p _ K (.inr la)

def elimEqGenPtEq (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : NSEq.AlgEqGt K (m
    + 1) (σ ⊕ Fin r))
    (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    Alg K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (mulSum p m (elimEqGtCoeffZero (genPtInlDef (p := p) (m := m) K σ r' r) (genPtInrDef K σ r' r))
    (eq7 p m w (shift p m (genPtInlDef K σ r' r) Q))).coeff I

lemma elim_elimEq_eq_mulSum {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : NSEq.AlgEqGt K (m + 1) (σ ⊕ Fin r)) (I : Mon
        fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : WittPt p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (elimEqGenPtEq (p := p) (m := m) K σ r' r w Q I) =
      (mulSum p m (elimEqGtCoeffZero x ν) (eq7 p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((genPt p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (genPt p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : VarT fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [CoreLib.JetTheory.Jet.genPt, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact CoreLib.JetTheory.Jet.eq_one_coeff_one (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (elimEqGtCoeffZero (genPtInlDef (p := p) (m := m) K σ r' r) (genPtInrDef K σ r' r) l k)) =
      elimEqGtCoeffZero x ν := by
    funext l k
    rcases k with a | k
    · simp only [elimEqGtCoeffZero, Sum.elim_inl, genPtInlDef, genPtInrDef, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [elimEqGtCoeffZero, Sum.elim_inr, genPtInlDef, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (WittPt.map (φ : _ →+* Ω) (genPtInlDef (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shift_eq_shift2 (fun l j hj => ?_) Q
    simp only [WittPt.map, genPtInlDef, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (elimEqGenPtEq (p := p) (m := m) K σ r' r w Q I) =
      ((mulSum p m (elimEqGtCoeffZero (genPtInlDef (p := p) (m := m) K σ r' r) (genPtInrDef K σ r' r))
        (eq7 p m w (shift p m (genPtInlDef K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, mulSum_map_eq_mulSum_eq_gt_map, map_eq_map14, shift_map_ringHom_eq φ, hshift, hcols]

lemma mem_wtLE_one2 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : Alg K dep} (hf : f ∈ wtLE p dep K 1 γ) : f ∈ wtLE p dep K 1 γ' := by
  rw [mem_wtLE_dep_iff] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma zero_le_wdeg_one2 {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    0 ≤ wdeg p (1 : ι → ℝ) a := by
  rw [wdeg, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, varWt, nsmul_eq_mul]
    positivity

lemma one_alg_mem_wtLE_zero {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : Alg K dep) ∈ wtLE p dep K 1 0 := by
  rw [mem_wtLE_dep_iff]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : Alg K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [wdeg]

lemma pow_mem_wtLE_mul2 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : Alg K dep}
    (hf : f ∈ wtLE p dep K 1 γ) (n : ℕ) : f ^ n ∈ wtLE p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_alg_mem_wtLE_zero
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_wtLE_dep_add ih hf
    convert this using 2
    push_cast
    ring

lemma alg_eq_gt_add {ι K : Type} [CommRing K] (v : VarT fun _ : ι => m + 1)
    (fn94 : v.1.2 = 0) : (X v : Alg K fun _ : ι => m + 1) ∈ wtLE p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [mem_wtLE_dep_iff]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, varWt, fn94,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma mul_coeff_mem_wtLE_one_add {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : Alg (Alg K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ wtLE p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ wtLE p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ wtLE p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_wtLE_dep_add (hF _) (hG _)

lemma one_alg_eq_gt {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : Alg (Alg K dep) fun _ : κ => m + 1).coeff b ∈ wtLE p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact one_alg_mem_wtLE_zero
  · exact Submodule.zero_mem _

lemma pow_coeff_mem_wtLE {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : Alg (Alg K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ wtLE p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ wtLE p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_alg_eq_gt (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := mul_coeff_mem_wtLE_one_add ih hF b
    convert this using 2
    push_cast
    ring

lemma prod_mem_coeff_mem_wtLE_one_sum {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → Alg (Alg K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ wtLE p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ wtLE p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_alg_eq_gt (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_coeff_mem_wtLE_one_add (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma genPt_eq_mem_wtLE {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : Alg K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ wtLE p _ K 1 γ) :
    ev K _ (genPtInlDef (p := p) (m := m) K σ r' r) f ∈ wtLE p _ K 1 γ := by
  let φ : (VarT fun _ : σ ⊕ Fin r => m + 1) →
      VarT fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (genPtInlDef (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (genPtInlDef (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [CoreLib.JetTheory.Jet.eq_one_coeff_one, rename_X]
      simp only [genPtInlDef, CoreLib.JetTheory.Jet.genPt, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, mem_wtLE_dep_iff]
  rw [mem_wtLE_dep_iff] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [wdeg, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma mem_wtLE_one_mul_add {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : Alg K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, pdeg p b l ≤ (d + 1) * p ^ m)
    (a : Mon fun _ : ι => m + 1) :
    CoreLib.JetTheory.Jet.D p K a Q ∈
      wtLE p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - wdeg p 1 a) := by
  rw [mem_wtLE_dep_iff]
  intro c hc
  obtain ⟨b, hb, h8⟩ := pdeg_eq_pdeg_add2 hc
  rw [wdeg_eq_sum_pdeg_div, wdeg_eq_sum_pdeg_div]
  have hsum : ∑ i, pdeg p b i = ∑ i, pdeg p c i + ∑ i, pdeg p a i := by
    rw [h8]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, pdeg p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (pdeg p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, pdeg p c i : ℕ) : ℝ) + ((∑ i, pdeg p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma genPt_eq_gt_add_one_coeff_zero2 {ι K : Type} [Field K] (i : ι) :
    (genPt p (fun _ : ι => m + 1) K i).coeff 0 ∈ wtLE p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (genPt p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [CoreLib.JetTheory.Jet.genPt, WittVector.coeff_mk]
  rw [this]
  exact alg_eq_gt_add _ rfl

lemma elimEq_genPt_eq_genPt {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    elimEqGtCoeffZero (genPtInlDef (p := p) (m := m) K σ r' r) (genPtInrDef K σ r' r) l k ∈
      wtLE p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mul_mem_wtLE_dep_add (genPt_eq_gt_add_one_coeff_zero2 (p := p) (m := m) (K := K) (Sum.inl l))
      (genPt_eq_gt_add_one_coeff_zero2 (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine mem_wtLE_one2 (le_of_eq ?_) this
    ring
  · simp only [elimEqGtCoeffZero, Sum.elim_inr]
    split_ifs
    · refine mem_wtLE_one2 ?_ (genPt_eq_gt_add_one_coeff_zero2 (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma mul_alg_eq_gt {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : Alg K dep}
    (hc : c ∈ wtLE p dep K 1 γ) (w : VarT fun _ : κ => m + 1) (b : Mon fun _ : κ => m + 1) :
    (C c * X w : Alg (Alg K dep) fun _ : κ => m + 1).coeff b ∈ wtLE p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma sum_elimEq_genPt_eq {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : VarT fun _ : σ ⊕ Fin r => m + 1) (b : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (elimEqGtCoeffZero (genPtInlDef (p := p) (m := m) K σ r' r) (genPtInrDef K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : Alg _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      wtLE p _ K 1 (2 * varWt p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => mul_alg_eq_gt ?_ _ _
  refine mem_wtLE_one2 (le_of_eq ?_) (pow_mem_wtLE_mul2 (elimEq_genPt_eq_genPt v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [varWt]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma mulSum_elimEq_genPt_eq {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : Alg (Alg K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ wtLE p _ K 1 (θ - wdeg p 1 a)) (h6 : ∀ a ∈ F.support, wdeg p 1 a ≤ θ)
    (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    (mulSum p m (elimEqGtCoeffZero (genPtInlDef (p := p) (m := m) K σ r' r) (genPtInrDef K σ r' r))
      F).coeff I ∈
      wtLE p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mulSum, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have x2 := prod_mem_coeff_mem_wtLE_one_sum (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * varWt p v))
    (fun v _ => pow_coeff_mem_wtLE (sum_elimEq_genPt_eq (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : Alg _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      wtLE p _ K 1 (θ - wdeg p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := mul_coeff_mem_wtLE_one_add hC x2 I
  refine mem_wtLE_one2 ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * varWt p v) = 2 * wdeg p 1 a := by
    simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := h6 a ha
  linarith

lemma elimEq_eq_mem_wtLE {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : NSEq.AlgEqGt K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, pdeg p a l ≤ (D + 1) * p ^ m)
    (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    elimEqGenPtEq (p := p) (m := m) K σ r' r w Q I ∈
      wtLE p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have h8 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (eq7 p m w (shift p m (genPtInlDef (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      wtLE p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - wdeg p 1 a) := by
    intro a
    rw [eq7, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [shift_coeff_eq]
      exact genPt_eq_mem_wtLE (mem_wtLE_one_mul_add D Q hQ a)
    · exact Submodule.zero_mem _
  have h6 : ∀ a ∈ (eq7 p m w (shift p m (genPtInlDef (p := p) (m := m) K σ r' r) Q)).support,
      wdeg p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have x2 := mem_support_iff.mp ha
    have h := hF a
    rw [mem_wtLE_dep_iff] at h
    obtain ⟨c, hc⟩ : ((eq7 p m w (shift p m (genPtInlDef (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => x2 (support_eq_empty.mp h)
    have := h c hc
    have := zero_le_wdeg_one2 (p := p) c
    linarith
  refine mem_wtLE_one2 ?_ (mulSum_elimEq_genPt_eq _ hF h6 I)
  push_cast
  push_cast at h8
  linarith

lemma mulSum_eq_gt_eq {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : Alg S fun _ : ι => m + 1) :
    mulSum p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : mulSum p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [mulSum, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma mulSum_elimEq_shift_ne (hInv : FactPrimeField18) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : NSEq.AlgEqGt K (m + 1) (σ ⊕ Fin r)) (x : WittPt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ →
        Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : Pred43 p m w (shift p m x Q)) (h8 : ExistsVarTAnd p m K x fun l k => (x l).coeff 0 * A l k)
    (h9 : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : eq7 p m w (shift p m x Q) ≠ 0) :
    mulSum p m (elimEqGtCoeffZero x ν) (eq7 p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose field171 x2 x3 using fun l' : σ ⊕ Fin r => h9 fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let centralizerRangeEq : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => x2 l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * x2 l' a - ∑ k', A (.inr k) k' * field171 l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => field171 l' k
  have eq_zero_and_pderivEq : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, elimEqGtCoeffZero x ν l a * centralizerRangeEq a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := x3 l' s
      have hx0 := hx (.inl s)
      simp only [elimEqGtCoeffZero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, centralizerRangeEq, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * x2 l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * field171 l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * field171 l' k + ∑ a, (ν (.inl s, a)).coeff 0 * x2 l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [elimEqGtCoeffZero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, centralizerRangeEq, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    h8 Ω (fun l l' => ∑ a, elimEqGtCoeffZero x ν l a * centralizerRangeEq a l') b
  have h10 : (fun l a => ∑ a', elimEqGtCoeffZero x ν l a' * centralizerRangeEq a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (eq_zero_and_pderivEq l a).symm
  rw [h10, Algebra.algebraMap_self, MvPolynomial.map_id, mulSum_eq_gt_eq, ← mulSum_eq_mulSum_eq_gt_sum_mul, hT, map_zero] at key
  exact key
end Section

end ExplicitBounds2.NS393.Zero4.FactPrimeField4

import Arithmetic.ExplicitBounds.RothTheorem.FactPrimeFintypeDecidableEqImp
import Arithmetic.CoreLib.JetTheory.OneVariableImp

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {arg9 : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem wdeg_eq_sum_mem (ω : ι → ℝ) (a : Mon dep) :
    wdeg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * varWt p v) := by
  simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem wdeg_eq_gt_mul_eq_mul_wdeg (c : ℝ) (ω : ι → ℝ) (a : Mon dep) :
    wdeg p (fun l => c * ω l) a = c * wdeg p ω a := by
  rw [wdeg_eq_sum_mem, wdeg_eq_sum_mem, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem alg_dep_mem_wtEq_dep_zero (ω : ι → ℝ) (x : K) : (C x : Alg K dep) ∈ wtEq p dep K ω 0 := by
  classical
  refine mem_wtEq_dep_iff.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [wdeg]
  · exact absurd rfl hb

theorem monomial_dep_mem_wtEq_dep (ω : ι → ℝ) (a : Mon dep) (x : K) :
    (monomial a x : Alg K dep) ∈ wtEq p dep K ω (wdeg p ω a) :=
  mem_wtEq_dep_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_wtGE_dep {ω : ι → ℝ} {γ γ' : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtEq p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ wtGE p dep K ω γ' :=
  mem_wtGE_dep_iff.2 fun b hb => by rw [mem_wtEq_dep_iff.1 hQ b hb]; exact h

theorem mem_wtLE {ω : ι → ℝ} {γ γ' : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtEq p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun b hb => by rw [mem_wtEq_dep_iff.1 hQ b hb]; exact h

theorem mem_wtLE_dep3 {ω : ι → ℝ} {γ γ' : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtLE p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun b hb => (mem_wtLE_dep_iff.1 hQ b hb).trans h

theorem mem_wtLE_dep4 {ω ω' : ι → ℝ} {γ : ℝ} {Q : Alg K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ wtLE p dep K ω γ) : Q ∈ wtLE p dep K ω' γ :=
  mem_wtLE_dep_iff.2 fun b hb => (wdeg_le_wdeg2 hω b).trans (mem_wtLE_dep_iff.1 hQ b hb)

theorem prod_mem_wtEq_dep_sum_mem {β : Type} (s : Finset β) (f : β → Alg K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ wtEq p dep K ω (g b)) : ∏ b ∈ s, f b ∈ wtEq p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact alg_dep_mem_wtEq_dep_zero ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_wtEq_dep (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem prod_mem_wtLE_dep_sum_mem {β : Type} (s : Finset β) (f : β → Alg K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ wtLE p dep K ω (g b)) : ∏ b ∈ s, f b ∈ wtLE p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact mem_wtLE (alg_dep_mem_wtEq_dep_zero ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_wtLE_dep_add (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem aeval_monomial_mem_wtEq (φ : VarT dep → Alg K arg9) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ wtEq p arg9 K ω (c v.1.1 * varWt p v)) (a : Mon dep) (x : K) :
    aeval φ (monomial a x) ∈ wtEq p arg9 K ω (wdeg p c a) := by
  rw [aeval_monomial, wdeg_eq_sum_mem, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_wtEq_dep (alg_dep_mem_wtEq_dep_zero (p := p) ω x) (prod_mem_wtEq_dep_sum_mem a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * varWt p v)) fun v _ => pow_mem_wtEq_dep_mul (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_monomial_mem_wtLE (φ : VarT dep → Alg K arg9) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ wtLE p arg9 K ω (c v.1.1 * varWt p v)) (a : Mon dep) (x : K) :
    aeval φ (monomial a x) ∈ wtLE p arg9 K ω (wdeg p c a) := by
  rw [aeval_monomial, wdeg_eq_sum_mem, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_wtLE_dep_add (mem_wtLE (alg_dep_mem_wtEq_dep_zero (p := p) ω x) le_rfl) (prod_mem_wtLE_dep_sum_mem a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * varWt p v)) fun v _ => pow_mem_wtLE_dep (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_mem_wtEq (φ : VarT dep → Alg K arg9) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ wtEq p arg9 K ω (c v.1.1 * varWt p v)) {Q : Alg K dep} {γ : ℝ}
        (hQ : Q ∈ wtEq p dep K c γ) :
    aeval φ Q ∈ wtEq p arg9 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_wtEq_dep_iff.1 hQ a ha]
  exact aeval_monomial_mem_wtEq φ c hφ a _

theorem aeval_mem_wtGE (φ : VarT dep → Alg K arg9) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ wtEq p arg9 K ω (c v.1.1 * varWt p v)) {Q : Alg K dep} {γ : ℝ}
        (hQ : Q ∈ wtGE p dep K c γ) :
    aeval φ Q ∈ wtGE p arg9 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    mem_wtGE_dep (aeval_monomial_mem_wtEq φ c hφ a _) (mem_wtGE_dep_iff.1 hQ a ha)

omit [Fact p.Prime] in
theorem rename_mem_wtEq {κ : Type} {arg25 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, arg25 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : Alg K arg25} (hQ : Q ∈ wtEq p arg25 K c γ) :
    rename (NSEq30.oneVariableImp φ h) Q ∈ wtEq p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show wdeg p ω _ = γ
  rw [NSEq30.wdeg_mapDomain_oneVariable_eq, hc]
  exact hQ (mem_support_iff.2 hb)

theorem eq_zero52 {ω : ι → ℝ} {γ : ℝ} {Q : Alg K dep} (hQ : Q ∈ wtEq p dep K ω γ)
    (h6 : ∀ b ∈ Q.support, wdeg p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact h6 b (mem_support_iff.2 hb) (mem_wtEq_dep_iff.1 hQ b (mem_support_iff.2 hb))

theorem aeval_eq_gt_mul_monomial_eq_aeval {σ : Type} (φ₁ φ₂ : σ → Alg K arg9) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section Sec114
variable {p : ℕ} [Fact p.Prime]

theorem sub_coeff_eq_sub {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem map_aeval_eq_aeval {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem zero_sub_one_mvPolynomial (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end Sec114

abbrev defElimDefFin (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def elimDefFin (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def eqDefPow (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def pow3 (p n : ℕ) (a : Mon (defElimDefFin n)) (o : Option (Fin 3)) : ℝ := (pdeg p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem zero_le_pow (p n : ℕ) (a : Mon (defElimDefFin n)) (o : Option (Fin
    3)) : 0 ≤ pow3 p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem wdeg_elimDef_eq_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : Mon (defElimDefFin
    n)) :
    wdeg p (elimDefFin ω c) a = ω 0 * pow3 p n a (some 0) + ω 1 * pow3 p n a (some
            1) + ω 2 * pow3 p n a
            (some 2) +
      c * pow3 p n a none := by
  rw [wdeg_eq_sum_pdeg_div, Fintype.sum_option, Fin.sum_univ_three]
  simp only [elimDefFin, Option.elim_none, Option.elim_some, pow3]
  ring

theorem eqDef_zero_eq (a b : ℝ) : eqDefPow a b 0 = a := if_neg (by decide)
theorem eqDef_one_eq (a b : ℝ) : eqDefPow a b 1 = a := if_neg (by decide)
theorem eqDef_eq (a b : ℝ) : eqDefPow a b 2 = b := if_pos rfl

theorem zero_le_elimDef {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ elimDefFin ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem zero_le_eqDef {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ eqDefPow a b l := by
  unfold eqDefPow
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def renameOneVariableDepEqGt : Alg (ModP.Fbar p) (defMapAlgebraFact n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar p) (defElimDefFin
    n) :=
  rename (NSEq30.oneVariableImp (dep := defElimDefFin n) (arg9 := defMapAlgebraFact n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def renameOneVariableDep : Alg (ModP.Fbar p) (fun _ : Fin 2 => n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar
    p)
    (defElimDefFin n) :=
  rename (NSEq30.oneVariableImp (dep := defElimDefFin n) (arg9 := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def genPtFinEq : WittVector p (Alg (ModP.Fbar p) (fun _ : Fin 2 => n)) :=
  genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 0 - genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 1

def genPtFbarSome : WittVector p (Alg (ModP.Fbar p) (defElimDefFin n)) :=
  genPt p (defElimDefFin n) (ModP.Fbar p) (some 2) - genPt p (defElimDefFin n) (ModP.Fbar p) none

def mapToRingHomAevalGen : WittVector p (Alg (ModP.Fbar p) fun _ : Fin 3 => n) :=
  WittVector.map (renameEqGtCastSuccOne p n).toRingHom (aevalGenPtFbar p n F)

def oneElimOne (v : VarT (defElimDefFin n)) : Alg (ModP.Fbar p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def oneElimOneEqGt (v : VarT (defElimDefFin n)) : Alg (ModP.Fbar p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def fbarUnitEq (v : VarT (defElimDefFin n)) : Alg (ModP.Fbar p) fun _ : Fin 3 => n :=
  ev (ModP.Fbar p) (fun _ : Unit => n) (aevalGenPtFin p n F) (oneElimOne p n v) * oneElimOneEqGt p n v

def aevalFbarUnitDef : Alg (ModP.Fbar p) (defElimDefFin n) →ₐ[ModP.Fbar p] Alg
    (ModP.Fbar p) fun _ : Fin 3 => n :=
  aeval (fbarUnitEq p n F)

def aevalEqGt3 : Alg (ModP.Fbar p) (fun _ : Fin 2 => n) →ₐ[ModP.Fbar p] Alg
    (ModP.Fbar p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (mapToRingHomAevalGen p n F).coeff v.1.2

theorem fbarUnit_none_eq_aevalGen (j : ℕ) (hj : j < n) : fbarUnitEq p n F ⟨(none, j), hj⟩ =
    (aevalGenPtFin p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem fbarUnit_some_eq (l : Fin 3) (j : ℕ) (hj : j < n) : fbarUnitEq p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem renameEq_eq_castSucc_one (v : VarT (defMapAlgebraFact n)) :
    renameEqGtCastSuccOne p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : Alg (ModP.Fbar p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem aevalFbar_renameOne_eq_renameEq (q : Alg (ModP.Fbar p) (defMapAlgebraFact n)) : aevalFbarUnitDef p n F
    (renameOneVariableDepEqGt p n q) = renameEqGtCastSuccOne p n q := by
  have h : (aevalFbarUnitDef p n F).comp (renameOneVariableDepEqGt p n) = renameEqGtCastSuccOne p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, renameOneVariableDepEqGt, rename_X, aevalFbarUnitDef, aeval_X, renameEq_eq_castSucc_one]
    exact fbarUnit_some_eq p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem map_renameEq_toRingHom_genPt (i : Fin 2) :
    WittVector.map (renameEqGtCastSuccOne p n).toRingHom (genPt p (defMapAlgebraFact n) (ModP.Fbar p) i) =
      genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) (Fin.castSucc i) :=
  NSEq30.map_rename_oneVariable_alg (dep := fun _ : Fin 3 => n) (arg9 := defMapAlgebraFact n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem aevalGen_eq_genPt_fin : aevalGenPtFin p n F () = genPt p (fun _ : Fin 3 => n)
    (ModP.Fbar p) 2 - mapToRingHomAevalGen p n F := by
  simp only
      [aevalGenPtFin, subRenameCastSucc, mapToRingHomAevalGen, aevalGenPtFbar, map_aeval_eq_aeval, map_renameEq_toRingHom_genPt, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem aevalFbar_genPt_coeff_eq {j : ℕ} (hj : j < n) :
    aevalFbarUnitDef p n F ((genPtFbarSome p n).coeff j) = (mapToRingHomAevalGen p n F).coeff j := by
  have hm : WittVector.map (aevalFbarUnitDef p n F).toRingHom (genPt p (defElimDefFin n) (ModP.Fbar p) (some
      2)) =
      genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, genPt, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (fbarUnitEq p n F) _).trans (fbarUnit_some_eq p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (aevalFbarUnitDef p n F).toRingHom (genPt p (defElimDefFin n) (ModP.Fbar p)
          none)).coeff i =
      (aevalGenPtFin p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, genPt, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (fbarUnitEq p n F) _).trans (fbarUnit_none_eq_aevalGen p n F i hi)
  calc aevalFbarUnitDef p n F ((genPtFbarSome p n).coeff j)
      = (WittVector.map (aevalFbarUnitDef p n F).toRingHom (genPtFbarSome p n)).coeff j :=
        (WittVector.map_coeff (aevalFbarUnitDef p n F).toRingHom (genPtFbarSome p n) j).symm
    _ = (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 2 -
          WittVector.map (aevalFbarUnitDef p n F).toRingHom (genPt p (defElimDefFin n) (ModP.Fbar p) none)).coeff
              j := by
        rw [genPtFbarSome, map_sub, hm]
    _ = (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 2 - aevalGenPtFin p n F ()).coeff j :=
        sub_coeff_eq_sub _ _ _ hg hj
    _ = (mapToRingHomAevalGen p n F).coeff j := by rw [aevalGen_eq_genPt_fin, sub_sub_cancel]

variable {p n F}

theorem aevalGen_coeff_mem_wtEq (hW : FactPrimeFintypeDecidableEqImp) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (aevalGenPtFin p n F ()).coeff j ∈
      wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p) (eqDefPow 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (zero_sub_one_mvPolynomial d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (aevalEqGt3 p n F).toRingHom (genPt p (fun _ : Fin 2 => n) (ModP.Fbar p)
      0) =
      genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, genPt, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (aevalEqGt3 p n F).toRingHom
      (genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 1)).coeff i =
      (mapToRingHomAevalGen p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, genPt, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (aevalGenPtFin p n F ()).coeff j = aevalEqGt3 p n F
      ((genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 0 -
      genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 1).coeff j) := by
    calc (aevalGenPtFin p n F ()).coeff j
        = (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 2 - mapToRingHomAevalGen p n F).coeff j :=
            by rw [aevalGen_eq_genPt_fin]
      _ = (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p) 2 -
            WittVector.map (aevalEqGt3 p n F).toRingHom
                (genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 1)).coeff j :=
          (sub_coeff_eq_sub _ _ _ h1 hj).symm
      _ = (WittVector.map (aevalEqGt3 p n F).toRingHom (genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 0 -
            genPt p (fun _ : Fin 2 => n) (ModP.Fbar p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, aevalEqGt3]
  refine aeval_mem_wtEq _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := NSEq30.pow_alg_dep_mem_wtEq_dep_mul (p := p) (K := ModP.Fbar p) (dep := fun _ : Fin 3 => n)
        (ω := eqDefPow 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, eqDef_eq] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, eqDefPow 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [eqDefPow, Fin.ext_iff]
    have he := rename_mem_wtEq (p := p) (K := ModP.Fbar p) (dep := fun _ : Fin 3 => n)
        (arg25 := defMapAlgebraFact n)
      (φ := Fin.castSucc) (ω := eqDefPow 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, mapToRingHomAevalGen, WittVector.map_coeff]
    exact he

theorem genPt_coeff_mem_wtEq (hW : FactPrimeFintypeDecidableEqImp) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (genPtFbarSome p n).coeff j ∈ wtEq p (defElimDefFin n) (ModP.Fbar p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (zero_sub_one_mvPolynomial e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have h6 : WittVector.map (renameOneVariableDep p n).toRingHom (genPtFinEq p n) = genPtFbarSome p n := by
    rw [genPtFinEq, map_sub, renameOneVariableDep, NSEq30.map_rename_oneVariable_alg,
        NSEq30.map_rename_oneVariable_alg] <;> rfl
  rw [← h6, WittVector.map_coeff]
  exact rename_mem_wtEq (p := p) (K := ModP.Fbar p) (dep := defElimDefFin n) (arg25 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end ExplicitBounds2.RothTheorem2

end

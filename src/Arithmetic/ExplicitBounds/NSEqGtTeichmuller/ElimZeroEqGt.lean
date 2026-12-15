import Arithmetic.ExplicitBounds.SumMemRangeSubOne
import Arithmetic.ExplicitBounds.NSEq.AlgEqGt

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def pow4 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mon dep) : ℕ :=
  Finsupp.weight (fun v : VarT dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem wdeg_one_eq_pow {ι : Type} (I : Mon fun _ : ι => n) :
    wdeg p 1 I = (pow4 p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [wdeg, pow4, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [varWt, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem pow_le_pow_sub {ι : Type} (hn : 0 < n) {I : Mon fun _ : ι => n} {k : ℕ}
    (h : wdeg p 1 I ≤ k) : pow4 p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [wdeg_one_eq_pow, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def eqToFinsetDef (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (Mon dep) :=
  (mon_dep_abs_wdeg (p := p) (dep := dep) b).toFinset

def eqToFilterEq (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (Mon dep) :=
  (eqToFinsetDef p dep t).filter fun I => wdeg p 1 I < t

theorem mem_eqTo_iff_wdeg_one_le {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : Mon dep} :
    I ∈ eqToFinsetDef p dep b ↔ wdeg p 1 I ≤ b := by
  rw [eqToFinsetDef, Set.Finite.mem_toFinset]
  rfl

theorem mem_eqTo_iff_wdeg {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : Mon dep} :
    I ∈ eqToFilterEq p dep t ↔ wdeg p 1 I < t := by
  rw [eqToFilterEq, Finset.mem_filter, mem_eqTo_iff_wdeg_one_le]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem eq_zero51 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem wdeg_zero_mon_dep (ω : ι → ℝ) : wdeg p ω (0 : Mon dep) = 0 := by
  rw [wdeg, map_zero]

theorem wdeg_add_eq_wdeg_add_wdeg2 (ω : ι → ℝ) (a b : Mon dep) : wdeg p ω (a + b) = wdeg p ω a + wdeg p ω b := by
  rw [wdeg, wdeg, wdeg, map_add]

theorem wdeg_one_single_one_eq_one (v : VarT dep) : wdeg p 1 (Finsupp.single v 1) = varWt p v := by
  simp [wdeg, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem alg_dep_mem_wtLE_dep {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : Alg K dep) ∈ wtLE p dep K ω γ :=
  mem_wtLE_dep_iff.2 fun a ha => by rwa [eq_zero51 ha, wdeg_zero_mon_dep]

theorem alg_dep_mem_wtGE_dep {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : Alg K dep) ∈ wtGE p dep K ω γ :=
  mem_wtGE_dep_iff.2 fun a ha => by rwa [eq_zero51 ha, wdeg_zero_mon_dep]

theorem one_alg_mem_wtLE_zero {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : Alg K dep) ∈ wtLE p dep K ω γ := by
  simpa using alg_dep_mem_wtLE_dep (1 : K) hγ

theorem one_alg_dep_mem_wtGE_dep {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : Alg K dep) ∈ wtGE p dep K ω γ := by
  simpa using alg_dep_mem_wtGE_dep (1 : K) hγ

theorem alg_mem_wtLE [Nontrivial K] {γ : ℝ} (v : VarT dep) (h : varWt p v ≤ γ) :
    (X v : Alg K dep) ∈ wtLE p dep K 1 γ :=
  mem_wtLE_dep_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, wdeg_one_single_one_eq_one]

theorem alg_dep_mem_wtGE [Nontrivial K] {γ : ℝ} (v : VarT dep) (h : γ ≤ varWt p v) :
    (X v : Alg K dep) ∈ wtGE p dep K 1 γ :=
  mem_wtGE_dep_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, wdeg_one_single_one_eq_one]

theorem wtLE2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : wtLE p dep K ω γ ≤ wtLE p dep K ω γ' :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

theorem wtGE_dep_wtGE_dep {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : wtGE p dep K ω γ ≤ wtGE p dep K ω γ' :=
  fun _ hQ => mem_wtGE_dep_iff.2 fun a ha => h.trans (mem_wtGE_dep_iff.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def eqWtLEMul {ι : Type} (ω : ι → ℝ) (u : ℝ) : NSAux32.RFiltration (NSEq.AlgEqGt K n ι) where
  F x := (wtLE p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : NSEq.AlgEqGt K n ι) ∈ wtLE p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [eq_zero51 ha, Set.mem_ofPred_eq, wdeg_zero_mon_dep]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ wtLE p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, wdeg_add_eq_wdeg_add_wdeg2, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem mem_eqWt_iff_mem_wtLE_mul {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : NSEq.AlgEqGt K n ι} :
    A ∈ (eqWtLEMul p K n ω u).F x ↔ A ∈ wtLE p _ K ω (x * u) := Iff.rfl

theorem monotone_eqWt {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (eqWtLEMul p K n ω u).F :=
  fun _ _ hxy _ hA => wtLE2 (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def fn121 {ζ : Type} (k : ℕ) (R : NSEq.AlgEqGt K n ζ) :
    NSEq.AlgEqGt K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((genPt p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - pow4 p a)) *
    ev K _ (fun w => genPt p (fun _ : Option ζ => n) K (some w) *
      sumMemRangeSubOne n (genPt p (fun _ : Option ζ => n) K none)) (monomial a 1))

def wtEqEqGt {ι κ : Type} (w : ℝ) (r : WittPt p κ (NSEq.AlgEqGt K n ι)) :
    Submodule K (NSEq.AlgEqGt K n ι) :=
  (wtEq p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def eval₂HomMapAlgebraMapEqGt2 : WittVector p (NSEq.AlgEqGt K n (α ⊕ β)) :=
  NSEq.eval₂HomMapAlgebraMap p K (fun a => genPt p _ K (.inl a)) den

def elimZeroEqGt : WittPt p (α ⊕ β) (NSEq.AlgEqGt K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num l * -sumMemRangeSubOne n (eval₂HomMapAlgebraMapEqGt2 p K n den)

def sumMemEqTo [Finite α] [Finite β] (t : ℕ) :
    NSEq.AlgEqGt K n (α ⊕ β) →ₗ[K] NSEq.AlgEqGt K n (α ⊕ β) :=
  ∑ I ∈ eqToFilterEq p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((eval₂HomMapAlgebraMapEqGt2 p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - pow4 p I)) *
      ev K _ (elimZeroEqGt p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem sumMem_den_num_eq [Finite α] [Finite β] (t : ℕ)
    (A : NSEq.AlgEqGt K n (α ⊕ β)) :
    sumMemEqTo p K n den num t A =
      ∑ I ∈ eqToFilterEq p (fun _ : α ⊕ β => n) t, D p K I A *
        ((eval₂HomMapAlgebraMapEqGt2 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - pow4 p I)) *
          ev K _ (elimZeroEqGt p K n den num) (monomial I 1)) := by
  simp [sumMemEqTo, LinearMap.sum_apply, mul_assoc]

def spanAbsExistsMonEq {ι : Type} (T : NSEq.AlgEqGt K n ι →ₗ[K] NSEq.AlgEqGt K n ι)
    (θ a : ℕ) (P : NSEq.AlgEqGt K n ι) :
    Submodule K (NSEq.AlgEqGt K n ι) :=
  Submodule.span K
    {x | ∃ I : Mon fun _ : ι => n, wdeg p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def mulSubOne (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def mulAddMulAddOne (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def addMulAdd3 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def addOneMulAddMul (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def addMulAdd2 (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def addMulAdd (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def FactPrimeImp (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : Alg K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ wtEq p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        inclOf p dep K h ∈ spanAbsExistsMonDep p (2 * S) Q

end ExplicitBounds2.NSEqGtTeichmuller

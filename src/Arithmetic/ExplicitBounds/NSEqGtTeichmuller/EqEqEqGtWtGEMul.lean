import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.ElimZeroEqGt
import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Support.NSAux.Eq.TeichmullerMulCoeffEqPowMulCoeff
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Sec24
variable {S σ : Type} [CommRing S]

theorem pow_mem_mul2 (Φ : NSAux32.RFiltration S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem prod_mem_pow_mem_sum_mem_mul (Φ : NSAux32.RFiltration S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact Φ.mul (pow_mem_mul2 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem leCoeff_prod_pow {Φ : NSAux32.RFiltration S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, NSAux32.LeCoeffMemMulPow Φ γ m (z v)) :
    NSAux32.LeCoeffMemMulPow Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (NSAux32.LeCoeffMemMulPow.one_one : NSAux32.LeCoeffMemMulPow Φ 0 m (1 : WittVector p S))
  | insert v s fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).aux409 (by push_cast; ring)

end Sec24

section finAdd
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def carrierEqAbs4 (M : ℝ → Submodule K A) : AddSubgroup (Alg A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (wdeg p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem mem_carrierEq_iff_coeff {M : ℝ → Submodule K A} {P : Alg A dep} :
    P ∈ carrierEqAbs4 p M ↔ ∀ J, P.coeff J ∈ M (wdeg p 1 J) := Iff.rfl

variable (p dep)

def eqEq2 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : NSAux32.RFiltration (Alg A dep) where
  F γ := carrierEqAbs4 p (M γ)
  one := mem_carrierEq_iff_coeff.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, wdeg_zero_mon_dep]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := mem_carrierEq_iff_coeff.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have tendstoAtTop : wdeg p 1 x.1 + wdeg p 1 x.2 = wdeg p 1 J := by
      rw [← wdeg_add_eq_wdeg_add_wdeg2, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (mem_carrierEq_iff_coeff.1 ha x.1) (mem_carrierEq_iff_coeff.1 hb x.2))
    rwa [tendstoAtTop] at this

end finAdd

section aux39
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def divPowTheoremZeroLe : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem zero_le_divPow2 : 0 ≤ divPowTheoremZeroLe p n := by
  unfold divPowTheoremZeroLe; positivity

theorem varWt_eq_pow_one_mul_divPow (v : VarT fun _ : ι => n) : varWt p v = (p : ℝ) ^ v.1.2 * divPowTheoremZeroLe p n := by
  simp only [varWt, divPowTheoremZeroLe]; ring

variable (p K n ι) in
def mulDivPowLe (γ : ℤ) (s : ℝ) : Submodule K (NSEq.AlgEqGt K n ι) := if (γ : ℝ) * divPowTheoremZeroLe p n
    ≤ s then ⊤ else ⊥

theorem mem_mulDiv {γ : ℤ} {s : ℝ} {x : NSEq.AlgEqGt K n ι} (h : (γ : ℝ) * divPowTheoremZeroLe
    p n ≤ s) :
    x ∈ mulDivPowLe p K n ι γ s := by
  simp [mulDivPowLe, h]

theorem eq_zero105 {γ : ℤ} {s : ℝ} {x : NSEq.AlgEqGt K n ι} (hx : x ∈ mulDivPowLe
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * divPowTheoremZeroLe p n ≤ s) : x = 0 := by
  simpa [mulDivPowLe, h] using hx

variable (p K n ι) in
def eqEqMulDivEq : NSAux32.RFiltration (Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n) :=
  eqEq2 p _ (mulDivPowLe p K n ι) (mem_mulDiv (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * divPowTheoremZeroLe p n ≤ s
    · by_cases h2 : (δ : ℝ) * divPowTheoremZeroLe p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * divPowTheoremZeroLe p n ≤ s + t := by linarith
        simp [mulDivPowLe, h1, h2, h3]
      · simp [mulDivPowLe, h2]
    · simp [mulDivPowLe, h1]

theorem mem_eqEq_iff_coeff_mem_mulDiv_wdeg {γ : ℤ} {P : Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n} :
    P ∈ (eqEqMulDivEq p K n ι).F γ ↔ ∀ J, P.coeff J ∈ mulDivPowLe p K n ι γ (wdeg p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def eqEqEqGt : NSAux32.RFiltration (Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n) :=
  eqEq2 p _ (fun γ s => wtLE p (fun _ : ι => n) K 1 (γ * divPowTheoremZeroLe p n - s)) (one_alg_mem_wtLE_zero (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * divPowTheoremZeroLe p n - (s + t) =
          (γ * divPowTheoremZeroLe p n - s) + (δ * divPowTheoremZeroLe p n - t) := by
        push_cast; ring
      change x * y ∈ wtLE p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * divPowTheoremZeroLe p n - (s + t))
      rw [e]; exact mul_mem_wtLE_dep_add hx hy

theorem mem_eqEq_iff_coeff_mem_wtLE_eq {γ : ℤ} {P : Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n} :
    P ∈ (eqEqEqGt p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ wtLE p (fun _ : ι => n) K 1 (γ * divPowTheoremZeroLe p n - wdeg p 1 J) := Iff.rfl

theorem monotone_eqEq : Monotone (eqEqEqGt p K n ι).F := by
  intro γ δ h P hP
  refine mem_eqEq_iff_coeff_mem_wtLE_eq.2 fun J => wtLE2 ?_ (mem_eqEq_iff_coeff_mem_wtLE_eq.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [zero_le_divPow2 (p := p) (n := n)]

variable (K) in
def wtGEEqGtOneWtLE (r : WittPt p κ (NSEq.AlgEqGt K n ι)) (lo hi e : ℝ) : Submodule K
    (NSEq.AlgEqGt K n ι) :=
  (wtGE p (fun _ : κ => n) K 1 lo ⊓ wtLE p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    wtLE p (fun _ : ι => n) K 1 e

variable {r : WittPt p κ (NSEq.AlgEqGt K n ι)}

private theorem wtLE_mul_wtLE_le_wtLE2 {dep : ι → ℕ} {a b : ℝ} :
    wtLE p dep K 1 a * wtLE p dep K 1 b ≤ wtLE p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_wtLE_dep_add hx hy

theorem wtGE_mul_wtGE_le {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : wtGEEqGtOneWtLE K r lo₁ hi₁ e₁ * wtGEEqGtOneWtLE K r lo₂ hi₂ e₂ ≤ wtGEEqGtOneWtLE K r lo hi e := by
  subst hl hh he
  have hw : (wtGE p (fun _ : κ => n) K 1 lo₁ ⊓ wtLE p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (wtGE p (fun _ : κ => n) K 1 lo₂ ⊓ wtLE p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (wtGE p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ wtLE p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨mul_mem_wtGE_dep ha.1 hb.1, mul_mem_wtLE_dep_add ha.2 hb.2⟩
  unfold wtGEEqGtOneWtLE
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw wtLE_mul_wtLE_le_wtLE2

theorem wtGE_le_wtGE {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    wtGEEqGtOneWtLE K r lo hi e ≤ wtGEEqGtOneWtLE K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (wtGE_dep_wtGE_dep hl) (wtLE2 hh)) hx) (wtLE2 he hy)

theorem mul_mem_wtGE_add {lo hi e e' : ℝ} {x y : NSEq.AlgEqGt K n ι} (hx : x ∈ wtGEEqGtOneWtLE K r
    lo hi e)
    (hy : y ∈ wtLE p (fun _ : ι => n) K 1 e') : x * y ∈ wtGEEqGtOneWtLE K r lo hi (e + e') := by
  have h : wtGEEqGtOneWtLE K r lo hi e * wtLE p (fun _ : ι => n) K 1 e' ≤ wtGEEqGtOneWtLE K r lo hi (e + e') := by
    unfold wtGEEqGtOneWtLE
    rw [mul_assoc]
    exact mul_le_mul' le_rfl wtLE_mul_wtLE_le_wtLE2
  exact h (Submodule.mul_mem_mul hx hy)

theorem mem_wtGE2 {lo hi e : ℝ} {x : NSEq.AlgEqGt K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ wtLE p (fun _ : ι => n) K 1 e) : x ∈ wtGEEqGtOneWtLE K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨one_alg_dep_mem_wtGE_dep hl, one_alg_mem_wtLE_zero hh⟩, by simp⟩ hx

variable (K r) in
def eqEqEqGtWtGEMul (c : ℝ) : NSAux32.RFiltration (Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n) :=
  eqEq2 p _
    (fun γ s => wtGEEqGtOneWtLE K r (γ * divPowTheoremZeroLe p n - s) (γ * divPowTheoremZeroLe p n) (c * (γ * divPowTheoremZeroLe p n) - s))
    (mem_wtGE2 (by simp) (by simp) (one_alg_mem_wtLE_zero (by simp))) fun γ δ s t =>
      wtGE_mul_wtGE_le (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem mem_eqEq_iff_coeff_mem_wtGE_mul {c : ℝ} {γ : ℤ} {P : Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n} :
    P ∈ (eqEqEqGtWtGEMul K r c).F γ ↔ ∀ J, P.coeff J ∈
      wtGEEqGtOneWtLE K r (γ * divPowTheoremZeroLe p n - wdeg p 1 J) (γ * divPowTheoremZeroLe p n)
        (c * (γ * divPowTheoremZeroLe p n) - wdeg p 1 J) := Iff.rfl

theorem mem_eqEq4 {c : ℝ} {γ δ : ℤ} {P : Alg (NSEq.AlgEqGt K n ι) fun _ : ι => n}
    (hI : P ∈ (eqEqMulDivEq p K n ι).F γ) (hT : P ∈ (eqEqEqGt p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (eqEqEqGtWtGEMul K r c).F γ := by
  refine mem_eqEq_iff_coeff_mem_wtGE_mul.2 fun J => ?_
  by_cases h : (γ : ℝ) * divPowTheoremZeroLe p n ≤ wdeg p 1 J
  · refine mem_wtGE2 (by linarith) (mul_nonneg (by exact_mod_cast hγ) zero_le_divPow2) ?_
    have := mem_eqEq_iff_coeff_mem_wtLE_eq.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [eq_zero105 (mem_eqEq_iff_coeff_mem_mulDiv_wdeg.1 hI J) h]
    exact zero_mem _

end aux39

end ExplicitBounds2.NSEqGtTeichmuller

module
public import Arithmetic.CoreLib.JetTheory.ProdMemRangeOneAdd

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSDepLeMem
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : fn2 K A (VarT dep → ℕ)} {D : ℕ} {n : VarT dep → ℕ → A}

variable (p c) in
structure DepLeMem (F : fn2 K A (VarT dep → ℕ)) (D : ℕ) (n : VarT dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.pullback (shift p D)).G (WeightEqIndWtEq p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : prodMemDep p c D n = ∏ l, ∏ i ∈ Finset.range M, eq35 p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem le123 [DecidableEq ι] (T : Alg A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ pdeg p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => pdeg p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem Struct4.depLe (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) : ∃ M ν, DepLeMem p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := le123 (p := p) (prodMemDep p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.zeroConstant_prodMem hc).aux228 hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.spanAbs_prodMem_le_pullback _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem DepLeMem.one_dep_one_sub (g : DepLeMem p c F D n M ν) (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (β : VarT dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.pullback (shift p D)).G (WeightEqIndWtEqWeightEqIndWt p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := prod_mem_dep_coeff hc (eq_zero43 K) zeroAdd_weightEq_dep_eq_dep weightEq_add (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.pullback _).mono (fun _ => WeightEqAndLe.weightEq_single_one) ?_
  simpa using sub_mem (h.prodMem_coeff_single_one hc β hl) h1

theorem DepLeMem.lead (g : DepLeMem p c F D n M ν) (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (a : Mon dep) :
    ∏ β : VarT dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.pullback (shift p D)).G (WeightEqIndWtEqWeightEqIndWt p a) := by
  have hle : ∀ a s : Mon dep, WeightEqIndWtEqWeightEqIndWt p a s → WeightEqIndWtEq2 p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.pullback (shift p D)).G (WeightEqIndWtEq2 p (Finsupp.single β 1)) := fun β =>
    (F.pullback _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.add_mem_pullback_shift β 0)
  have := (F.pullback (shift p D)).prod_mem_sub_prod zeroAdd_weightEq_dep_eq hle weightEq_add2 Finset.univ
    (fun β _ => (F.pullback _).pow_mem_pow2 zeroAdd_weightEq_dep_eq (hn β) (a β))
    fun β _ => (F.pullback _).pow_sub_pow_mem zeroAdd_weightEq_dep_eq hle weightEq_add2 (hn β) (g.one_dep_one_sub h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem prod_varT_dep_one_one_eq {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : VarT dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨fn154 a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem DepLeMem.eqEq4 (g : DepLeMem p c F D n M ν) (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (z : ι → ℤ) :
    ∏ β : VarT dep, fn13 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : VarT dep, ∏ k ∈ Finset.range (β.1.2 + 1), fn13 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := zero_lt13 (p := p)
  have h6 : ∀ w w' : VarT dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => fn13 c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : VarT dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [prod_varT_dep_one_one_eq fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (intPt p A z) (prodMemDep p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => dep_intPt_dep_eq (eq_zero43 K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_eq_gt _ fun l _ => F.prod_mem_eq_gt _ fun i _ =>
      wittVector_mem hc.zero (F.pow_mem_eq_gt (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_mem_sub_one h6 _ fun l _ => F.prod_mem_sub_one h6 _ fun i hi => ?_
    refine wittVector_sub_one_mem hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.pow_mem_eq_gt (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact h6 _ _ (hs.le_pow_pow_add (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.dep_intPt_prodMem_eq hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => h6 w w' hw) h4 h3

end CoreLib.JetTheory.Jet.NSDepLeMem

module
public import Arithmetic.CoreLib.JetTheory.DepIntPtDepEq
public import Arithmetic.CoreLib.JetTheory.WeightEqIndWtEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSDepLeMem
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure Struct4 (F : fn2 K A (VarT dep → ℕ)) (D : ℕ) (n : VarT dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : VarT dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem eq_zero43 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : fn2 K A (VarT dep → ℕ)} {D : ℕ} {n : VarT dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem Struct4.pow_mem_pow2 (h : Struct4 p F D n) (β : VarT dep) (i s : ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.pow_mem_pow2 zeroAdd_eq_gt_eq (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem Struct4.pow_eq_zero (h : Struct4 p F D n) (β : VarT dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.pow_mem_pow2 β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def prodMemRangeOneAdd (D : ℕ) (n : VarT dep → ℕ → A) (β : VarT dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, fn13 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem Struct4.prodMem_mem_eq_gt (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (β : VarT dep) (z : ℤ) :
    prodMemRangeOneAdd p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : ZeroAddImp fun (m : ℕ) (w : VarT dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (sum_mem_range_pow D β.1.2), hw.2⟩) (F.prod_mem_sum_mem hR _ fun i _ => ?_)
  refine wittVector_mem hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem_pow2 β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem Struct4.prod_mem_range_one (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (β : VarT dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, fn13 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * prodMemRangeOneAdd p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), fn13 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), fn13 c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, fn13 c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.pow_eq_zero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, zero_eq_one4 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, prodMemRangeOneAdd, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact mul_sub_eq_one hc (eq_zero43 K) (h.nil β i) _

omit [Fintype ι] in
theorem Struct4.coeff_zero_eq_one (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (β : VarT dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      fn13 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using eq104 (S := K) hc.zero (pow_ne_zero2 (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, pow_wittVector_eq_sum K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [pow_wittVector_eq_sum K hc.zero (Nat.lt_succ_self _), h.pow_eq_zero β (by omega)]
      exact eq104 hc.zero (pow_ne_zero2 _)

variable (p) in
def shift (D : ℕ) : Mon dep →+ (VarT dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def eqGtEqGt3 : Finset (Σ _ : VarT dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem mem_eqGt_dep_iff {a : Σ _ : VarT dep, ℕ} : a ∈ eqGtEqGt3 dep ↔ a.2 ≤ a.1.1.2 := by
  simp [eqGtEqGt3]

variable (p c) in
def prodMemDep (D : ℕ) (n : VarT dep → ℕ → A) : Alg A dep :=
  ∏ a ∈ eqGtEqGt3 dep, eq35 p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem Struct4.add_mem_pullback_shift (h : Struct4 p F D n) (β : VarT dep) (e : ℕ) :
    n β (D + e) ∈ (F.pullback (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]

omit [Fintype ι] [CharP K p] in
theorem Struct4.add_one_sub_mem (h : Struct4 p F D n) (β : VarT dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.pullback (shift p D)).G (WeightEqIndWtEq p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.pullback _).mono (fun _ hs => hs ▸ weightEq_single_one_pow β hk) (h.add_mem_pullback_shift β _)

omit [Fintype ι] [CharP K p] in
theorem Struct4.nil' (h : Struct4 p F D n) (β : VarT dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem Struct4.zeroConstant_prodMem (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) : ZeroConstantCoeffEq p (prodMemDep p c D n) :=
  zeroConstant_prod_mem _ fun a _ => zeroConstant_dep hc (eq_zero43 K) _ _ (h.nil' a.1 _)

theorem Struct4.spanAbs_prodMem_le_pullback (h : Struct4 p F D n) (u : ι → ℕ) :
    spanAbsExistsPdegEq p K (prodMemDep p c D n) u ≤ (F.pullback (shift p D)).G (WeightEqIndWtEq p u) := by
  have hg : (F.pullback (shift p D)).Pred3 (fun I => WeightEqIndWtEq p (pdeg p I)) (prodMemDep p c D n) :=
    fn2.Pred3.aux5 (zeroAdd_mon_dep_eq zeroAdd_weightEq_dep_eq_dep) _
      fun a ha => pred_dep (eq_zero43 K) zeroAdd_weightEq_dep_eq_dep (h.add_one_sub_mem a.1 (mem_eqGt_dep_iff.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem Struct4.dep_intPt_prodMem_eq (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (z : ι → ℤ) :
    ev A dep (intPt p A z) (prodMemDep p c D n) =
      ∏ β : VarT dep, ∏ k ∈ Finset.range (β.1.2 + 1), fn13 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [prodMemDep, map_prod, eqGtEqGt3, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [dep_intPt_dep_eq (eq_zero43 K), eq190 hc.zero β.2 _ (h.nil β _), e]

theorem Struct4.prodMem_coeff_single_one (h : Struct4 p F D n) (hc : ZeroEqOneEqOne p c) (β : VarT dep) (hl : 0 < dep β.1.1) :
    (prodMemDep p c D n).coeff (Finsupp.single (fn154 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.pullback (shift p D)).G (WeightEqAndLe p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := prod_mem_dep_coeff hc (eq_zero43 K) zeroAdd_weightEq_dep_eq_dep weightEq_add (eqGtEqGt3 dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.add_one_sub_mem a.1 (mem_eqGt_dep_iff.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : VarT dep, ℕ) ∈ eqGtEqGt3 dep := mem_eqGt_dep_iff.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨x2, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := mem_eqGt_dep_iff.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, h6⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have h8 : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => x2 (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, h8])
  refine (F.pullback _).mono ?_ (h.add_mem_pullback_shift γ _)
  rintro s rfl
  refine ⟨by rw [← h6, ← he]; exact weightEq_single_one_pow γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end CoreLib.JetTheory.Jet.NSDepLeMem

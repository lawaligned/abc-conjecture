import Arithmetic.Assembly.FactPrimeFintype

open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp (Fpbar Eq6 fn216)
open CoreLib.JetTheory.Jet (Mon VarT Alg weightEqGt indWt)

noncomputable section
namespace Arithmetic2.Assembly.NSAddMonoidAlgebra

section Grading
variable {K : Type} [Field K] {M : FinSystem.{0} K} {κ : Type} (G : Eq6 M κ)

theorem prOf_empty_eq_zero : G.prOf ∅ = 0 := by simp [Eq6.prOf]

open Classical in
theorem prOf_mul_eq_mem (s : Set κ) (t : κ) :
    G.prOf s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.prOf_eq t, G.prOf_mul_prOf_eq_prOf_inter]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, prOf_empty_eq_zero]

open Classical in
theorem mul_eq_zero4 (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.neImpImp _ _ h

theorem sum_mem_support_eq : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem prOf_eq_sum_mem2 (s : Finset κ) : G.prOf ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prOf_empty_eq_zero]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.prOf_union_eq_prOf (by simpa using ha), G.prOf_eq, ih,
      Finset.sum_insert ha]

theorem aux126 (x y : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [sum_mem_support_eq, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem mul_eq_zero2 {x : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [sum_mem_support_eq, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem eq_zero40 {x : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [sum_mem_support_eq, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => mul_eq_zero2 G (h u)

theorem mem_aux_one_iff_prOf_one_eq {s : Set κ} {x : Unit → M.toLatticeSystem.W} :
    x ∈ (G.aux36 s).1 ↔ ∀ i, (G.prOf s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' => f.1 (y i)) (G.prOf_mul_prOf_eq_prOf_inter s s)
  simpa [Set.inter_self] using e

def Eq11 [Add κ] (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem prOf_mul_eq_mul [Add κ] {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {δ : κ} (hf : Eq11 G f δ)
    (s : Set κ) : G.prOf s * f = f * G.prOf {t | t + δ ∈ s} := by
  classical
  calc G.prOf s * f = ∑ u ∈ G.π.support, G.prOf s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_mem_support_eq, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, prOf_mul_eq_mem]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.prOf {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [Eq6.prOf, Finsupp.sum]

theorem commute_prOf [Add κ] {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {δ : κ} (hf : Eq11 G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.prOf s) := by
  rw [Commute, SemiconjBy, prOf_mul_eq_mul G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem Eq11.mul [AddSemigroup κ] {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {δ δ' : κ} (hf : Eq11 G f δ)
    (hg : Eq11 G g δ') : Eq11 G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem Eq11.pow [AddMonoid κ] {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {δ : κ} (hf : Eq11 G f δ) (n : ℕ) :
    Eq11 G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem mem_bot_sub_unit {x : Unit → M.toLatticeSystem.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.bot_sub_one_eq, Submodule.mem_bot]

theorem mul_one_eq_one (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (w : M.toLatticeSystem.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section MulCoeffMul
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type} {dep : ι → ℕ} (G : Eq6 M (VarT dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : VarT dep → V)

def MulCoeffMul (c c' : (VarT dep → ℕ) → V) (F : AddMonoidAlgebra M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' (Mon dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (VarT dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' (Mon dep)}
  {w w' : V}

theorem MulCoeffMul.mono [IsOrderedAddMonoid V] (h : MulCoeffMul G wt c c' F w) (hw : w' ≤ w) :
    MulCoeffMul G wt c c' F w' :=
  fun a t t' h6 => (add_le_add_right hw _).trans (h a t t' h6)

theorem mulCoeff_zero : MulCoeffMul G wt c c' 0 w := fun a t t' h6 => by simp at h6

theorem MulCoeffMul.add (h : MulCoeffMul G wt c c' F w) (h' : MulCoeffMul G wt c c' F' w) :
    MulCoeffMul G wt c c' (F + F') w := by
  intro a t t' h6
  by_contra hlt
  apply h6
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem MulCoeffMul.aux36 (h : MulCoeffMul G wt c c' F w) (h' : MulCoeffMul G wt c c' F' w) :
    MulCoeffMul G wt c c' (F - F') w := by
  intro a t t' h6
  by_contra hlt
  apply h6
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem mulCoeff_sum_mem {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' (Mon dep)} (h : ∀ k ∈ s, MulCoeffMul G wt c c' (F k) w) :
    MulCoeffMul G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mulCoeff_zero : MulCoeffMul G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem mulCoeff_single {m : Mon dep} {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    MulCoeffMul G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' h6
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h6
  split_ifs at h6 with ha
  · subst ha; exact h t t' h6
  · simp at h6

theorem MulCoeffMul.mul [IsOrderedAddMonoid V] (h' : MulCoeffMul G wt c' c'' F' w')
    (h : MulCoeffMul G wt c c' F w) : MulCoeffMul G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' h6
  by_contra hlt
  apply h6
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [aux126]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem mulCoeff_one_zero (hc : ∀ t, c t ≤ c' t) : MulCoeffMul G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine mulCoeff_single fun t t' h6 => ?_
  rw [mul_one, mul_eq_zero4] at h6
  split_ifs at h6 with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl h6

theorem MulCoeffMul.pow [IsOrderedAddMonoid V] (h : MulCoeffMul G wt c c F w) (n : ℕ) :
    MulCoeffMul G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (mulCoeff_one_zero fun _ => le_rfl : MulCoeffMul G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem MulCoeffMul.mulCoeff_pow_sub_pow [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' (Mon dep)} {x : V} (hA : MulCoeffMul G wt c c A x)
    (hB : MulCoeffMul G wt c c B x) (hAB : MulCoeffMul G wt c c (A - B) (x + x)) (v : ℕ) :
    MulCoeffMul G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact mulCoeff_zero
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem mulCoeff_single_zero {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {δ : VarT dep → ℕ} (hf : Eq11 G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : MulCoeffMul G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine mulCoeff_single fun t t' h6 => ?_
  rw [mul_assoc, hf t, ← mul_assoc, mul_eq_zero4] at h6
  split_ifs at h6 with ht
  · subst ht; simpa using h t
  · simp at h6

theorem mulCoeff_single_zero_prOf {s : Set (VarT dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    MulCoeffMul G wt c c' (AddMonoidAlgebra.single 0 (G.prOf s)) w := by
  refine mulCoeff_single fun t t' h6 => ?_
  rw [mul_assoc, prOf_mul_eq_mem] at h6
  split_ifs at h6 with hs
  · rw [mul_eq_zero4] at h6
    split_ifs at h6 with ht
    · subst ht; simpa using h _ hs
    · simp at h6
  · simp at h6

theorem mulCoeff_single_one [IsOrderedAddMonoid V] (β : VarT dep) :
    MulCoeffMul G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine mulCoeff_single fun t t' h6 => ?_
  rw [mul_one, mul_eq_zero4] at h6
  split_ifs at h6 with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at h6

theorem mulCoeff_eq_gt_zero [IsOrderedAddMonoid V] (hw : ∀ a : Mon dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' (Mon dep)) :
    MulCoeffMul G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end MulCoeffMul

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : VarT dep → V)

def sumMemSmul (S : Finset (VarT dep)) (t : VarT dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem sumMem_univ_eq_zero (t : VarT dep → ℕ) : sumMemSmul wt Finset.univ t = 0 := by
  simp [sumMemSmul]

theorem sumMem_add_single_eq {S : Finset (VarT dep)} {β : VarT dep} (hβ : β ∈ S) (n : ℕ)
    (t : VarT dep → ℕ) : sumMemSmul wt S (t + Pi.single β n) = sumMemSmul wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem sumMem_insert_eq_sumMem {S : Finset (VarT dep)} {β : VarT dep} (hβ : β ∉ S)
    (t : VarT dep → ℕ) : sumMemSmul wt (insert β S) t = sumMemSmul wt S t - t β • wt β := by
  rw [sumMemSmul, sumMemSmul, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem sumMem_add_eq_sumMem {S : Finset (VarT dep)} (s : Mon dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : VarT dep → ℕ) :
    sumMemSmul wt S (t + s) = sumMemSmul wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, sumMemSmul, sumMemSmul]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end Arithmetic2.Assembly.NSAddMonoidAlgebra

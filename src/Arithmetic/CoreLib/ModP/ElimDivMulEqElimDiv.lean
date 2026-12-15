module

public import Arithmetic.CoreLib.ModP.NatDegreeIffStructEq

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAux14

variable {k : Type} [Field k] {ι : Type}

open Classical in
def elimEqEqZero (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if elimEqGtSubMul l f g = 0 then 0 else a - elimSubNatDegree b (maxNatDegreeDef f g) (elimEqGtSubMul l f g)

def sumMemElimEq (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, elimEqEqZero (a v) (b v) (l v) f g + maxNatDegreeDef f g

theorem mulAdd_eq_sub_mul (a : ℕ) (b l : OnePoint k) (f g : k[X]) : mulAdd_sub_one a b l f g = a - 2 * elimEqEqZero a b l f g := by
  unfold mulAdd_sub_one elimEqEqZero
  split_ifs
  · simp
  · omega

theorem mul_eq_sum_mem_sub_mul_sumMem (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    mul5 a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * sumMemElimEq a N b l f g := by
  simp only [mul5, sumMemElimEq, mulAdd_eq_sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem elimEq_natDegree_le_maxNat (l : OnePoint k) (f g : k[X]) : (elimEqGtSubMul l f g).natDegree ≤ maxNatDegreeDef f g :=
  elimEq_natDegree_le l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem ne_zero_and_struct (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ Struct38 a N b l (sumMemElimEq a N b l f g) (c * f) (c * g) := by
  classical
  have h : Struct38 (fun v => a v - elimEqEqZero (a v) (b v) (l v) f g) N b l (maxNatDegreeDef f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (powDvd_iff_eq_zero (elimEq_natDegree_le_maxNat _ f g)).2 ?_⟩
    unfold elimEqEqZero
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, prodMem_ne_zero _ N b, h.mul (prodMem_natDegree_le_sum _ N b) (fun v fn94 => powDvd_sum_mem_prodMem _ b fn94)
    fun v _ => by omega⟩

theorem sum_mem_le_sumMem (hb : Set.InjOn b N) (h : Struct38 a N b l D x y) (h6 : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ sumMemElimEq a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := ne_zero_and_struct a N b l f g
  refine hs.sum_le7 hb h fun e => mul_ne_zero hc (sub_ne_zero.2 h6) ?_
  rw [← e]
  ring

theorem eq_mul_and_eq (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem maxNat_mul_eq_natDegree {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    maxNatDegreeDef (c * f) (c * g) = c.natDegree + maxNatDegreeDef f g := by
  unfold maxNatDegreeDef
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem sumMem_le (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : Struct38 a N b l D (c * f) (c * g)) : sumMemElimEq a N b l f g ≤ D := by
  have hD : c.natDegree + maxNatDegreeDef f g ≤ D := maxNat_mul_eq_natDegree hc hfg ▸ max_le h.natDegreeLe h.natDegreeLe2
  obtain ⟨E, rfl⟩ : ∃ E, D = E + maxNatDegreeDef f g := ⟨D - maxNatDegreeDef f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have fn94 : ∀ v ∈ N, PowDvdLoc (b v) E (elimEqEqZero (a v) (b v) (l v) f g) c := fun v fn94 => by
    unfold elimEqEqZero
    split_ifs with h0
    · exact powDvd_zero3 _ _ _
    · have h1 := (powDvd_iff_le_elimSub (elimEq_mul_eq_mul (l v) c f g ▸ mul_ne_zero hc h0) (h.fn300 v)).1 (h.memPowDvdElimEq v fn94)
      rw [elimEq_mul_eq_mul, elimSub_add_mul_eq _ hE (elimEq_natDegree_le_maxNat _ f g) hc h0] at h1
      exact (powDvd_iff_le_elimSub hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := eq_sum_mem_add _ b N hb hc hE fn94
  unfold sumMemElimEq
  omega

theorem sumMem_eq2 (hb : Set.InjOn b N) (h : Struct38 a N b l D x y) (h' : Struct38 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    sumMemElimEq a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := eq_mul_and_eq hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have h6 : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sum_mem_le_sumMem hb h' h6
  have h2 := sumMem_le hb hfg hc h
  omega

theorem eq80 (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem div_mul_eq_div {u : k} (hu : u ≠ 0) (s t : k) : div2 (u * s) (u * t) = div2 s t := by
  unfold div2
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem elimDiv_mul_eq_elimDiv {u : k} (hu : u ≠ 0) (f g : k[X]) : elimDivCoeff (C u * f) (C u * g) = elimDivCoeff f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [elimDivCoeff, maxNatDegreeDef, natDegree_C_mul hu, div_mul_eq_div hu]
  | coe v => simp [elimDivCoeff, div_mul_eq_div hu]

theorem aux242 (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |mulAdd_sub_one a b l f g - mulAdd_sub_one a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold mulAdd_sub_one
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end CoreLib.ModP.NSAux14

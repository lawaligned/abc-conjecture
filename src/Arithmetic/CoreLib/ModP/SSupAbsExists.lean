module

public import Arithmetic.CoreLib.ModP.IsCoprimeAndZeroLe

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux23

section Sec133
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem eq_gt_mul_div {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem defOne_eq_mul_or (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → defOnePointEq a N f g = 2 * G ∨ defOnePointEq a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := le_sum_mem_and (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := mul_eq_mul_imp_mul_eq_gt (Set.injOn_id _) hG h h' hd hfg
  rw [eq_gt_mul_div ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem zero_le_defOne (ha : ∀ v, Even (a v)) (h : IsCoprimeAndIsCoprime a N f g) : 0 ≤ defOnePointEq a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := isCoprime_and_zero_le a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem isCoprime4 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < defOnePointEq a N f g) : IsCoprimeAndIsCoprime a N f g := by
  obtain ⟨G, hG⟩ := defOne_eq_mul_or ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem elimDiv_eq_elimDiv_or (ha : ∀ v, Even (a v)) (h : IsCoprimeAndIsCoprime a N f g) (h' : IsCoprime f' g') :
    elimDivCoeff f g = elimDivCoeff f' g' ∨ defOnePointEq a N f' g' ≤ -defOnePointEq a N f g := by
  obtain ⟨G, hG⟩ := defOne_eq_mul_or ha N
  have h0 := zero_le_defOne ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < defOnePointEq a N f' g'
  · exact Or.inl (elimDiv_eq_elimDiv3 h.1 h' (mul_eq_mul12 ha h.1 h' (by omega) hp))
  · right
    omega

theorem elimDiv_eq_elimDiv2 (ha : ∀ v, Even (a v)) (h : IsCoprimeAndIsCoprime a N f g) (h' : IsCoprime f' g')
    (hp : 0 < defOnePointEq a N f' g') : elimDivCoeff f g = elimDivCoeff f' g' := by
  have h0 := zero_le_defOne ha h
  exact (elimDiv_eq_elimDiv_or ha h h').resolve_right (by omega)

def sSupAbsExists (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ defOnePointEq a N f g = x}

theorem sSup_eq_defOne (h : IsCoprimeAndIsCoprime a N f g) : sSupAbsExists a N = defOnePointEq a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem aux275 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |sSupAbsExists a N - sSupAbsExists a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := isCoprime_and_zero_le a ha N
  obtain ⟨f', g', h', -⟩ := isCoprime_and_zero_le a' ha' N
  have h1 := abs_le.1 (aux331 a a' N f g)
  have h2 := abs_le.1 (aux331 a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [sSup_eq_defOne h, sSup_eq_defOne h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem defOne_le_sum_mem (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    defOnePointEq a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, mulAdd_sub_one (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold mulAdd_sub_one
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold defOnePointEq mul5
  omega
end Sec133

section Expand
variable {k : Type} [Field k]

theorem maxNat_expand_eq_mul (q : ℕ) (f g : k[X]) : maxNatDegreeDef (expand k q f) (expand k q g) = q * maxNatDegreeDef f g := by
  simp only [maxNatDegreeDef, natDegree_expand, mul_comm _ q, mul_max]

theorem elimEq_expand_eq_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    elimEqGtSubMul l (expand k q f) (expand k q g) = expand k q (elimEqGtSubMul l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [elimEqGtSubMul]

theorem rootMultiplicity_pow_eq_mul_rootMultiplicity (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem elimSub_mul_expand_eq (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    elimSubNatDegree b (p * D) (expand _ p q) = p * elimSubNatDegree b D q := by
  induction b using OnePoint.rec with
  | infty => simp [elimSubNatDegree, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, rootMultiplicity_pow_eq_mul_rootMultiplicity v q (Fact.out : p.Prime).ne_zero]

theorem mulAdd_mul_expand_eq (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    mulAdd_sub_one (p * a) b l (expand _ p f) (expand _ p g) = p * mulAdd_sub_one a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold mulAdd_sub_one
  rw [elimEq_expand_eq_expand, maxNat_expand_eq_mul, elimSub_mul_expand_eq]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem defOne_eq_gt_mul_expand_eq_mul (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    defOnePointEq (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * defOnePointEq a N f g := by
  simp only [defOnePointEq, mul5, mulAdd_mul_expand_eq, maxNat_expand_eq_mul, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem elimDiv_expand_eq_elimDiv (f g : (ZMod p)[X]) : elimDivCoeff (expand _ p f) (expand _ p g) = elimDivCoeff f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [elimDivCoeff, maxNat_expand_eq_mul, coeff_expand_mul' hp]
  | coe v => simp [elimDivCoeff, expand_eval, ZMod.pow_card]

theorem natDegree_eq_gt_mul {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : NatDegreeLeAndNatDegreeLe n N b l D x y) :
    NatDegreeLeAndNatDegreeLe (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v fn94 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [elimEq_expand_eq_expand, elimSub_mul_expand_eq]
    rcases h v fn94 with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem prodMem_eq_gt_mul {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    prodMemElim (fun v => p * n v) N b = expand _ p (prodMemElim n N b) := by
  rw [ZMod.expand_card, prodMemElim, prodMemElim, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem isCoprime_eq_gt_mul {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsCoprimeAndIsCoprime a N f g) : IsCoprimeAndIsCoprime (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (zero_le_defOne ha h).lt_or_eq with h0 | h0
  · refine isCoprime4 (fun v => (ha v).mul_left p) hfg ?_
    rw [defOne_eq_gt_mul_expand_eq_mul]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [defOne_eq_gt_mul_expand_eq_mul, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := le_sum_mem_and (fun v => a v / 2) N id id (Set.injOn_id _)
  have h6 : G = 0 := by
    have key := mul_eq_mul_imp_mul_eq_gt (Set.injOn_id _) hG hs hs' hd h.1
    rw [eq_gt_mul_div ha] at key
    unfold defOnePointEq at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst h6
  have he := natDegree_eq_gt_mul hs
  have h8 := natDegree_eq_gt_mul hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he h8
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      prodMemElim (fun v => p * (a v / 2)) N id := by
    rw [prodMem_eq_gt_mul, ← hd, map_sub, map_mul, map_mul]
  have key := mul_eq_mul_imp_mul_eq_gt (G := 0) (Set.injOn_id _) (Nat.zero_le _) he h8 hd' h'
  have h9 : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [h9] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end CoreLib.ModP.NSAux23

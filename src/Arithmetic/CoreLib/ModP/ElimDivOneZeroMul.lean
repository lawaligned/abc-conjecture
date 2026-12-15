module

public import Arithmetic.CoreLib.ModP.ElimZeroEq

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAux22

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def aux36 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  linForm D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem aux_natDegree_le2 (D : ℕ) (q : k[X]) : (aux36 γ D q).natDegree ≤ D :=
  linForm_natDegree_le D q natDegree_linear_le natDegree_linear_le

theorem linForm_aux_eq_linForm (D : ℕ) (q : k[X]) (x y : A) : linForm D (aux36 γ D q) x y =
    linForm D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [aux36, linForm_eq_linForm_one D q natDegree_linear_le natDegree_linear_le, linForm_one_mul_add, linForm_one_mul_add]

theorem aux_eq_aux_mul (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : aux36 γ' D (aux36 γ D q) = aux36 (γ * γ') D q := by
  rw [aux36, linForm_aux_eq_linForm, aux36]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem aux_one_eq {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux36 1 D q = q := by
  simpa [aux36] using linForm_one_eq hq

theorem aux_inv_aux_eq {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux36 γ⁻¹ D (aux36 γ D q) = q := by
  rw [aux_eq_aux_mul, mul_inv_cancel, aux_one_eq hq]

theorem aux_zero_eq_zero2 (D : ℕ) : aux36 γ D 0 = 0 := by
  simp [aux36, linForm]

theorem aux_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux36 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← aux_inv_aux_eq γ hq, h, aux_zero_eq_zero2], fun h => h ▸ aux_zero_eq_zero2 γ D⟩

theorem aux_add_mul_eq {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    aux36 γ (D + E) (p * q) = aux36 γ D p * aux36 γ E q := linForm_add_mul_eq hp hq _ _

theorem aux_pow_eq_aux {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : aux36 γ n (L ^ n) = aux36 γ 1 L ^ n := linForm_pow_eq_linForm hL n _ _

theorem elimEq_eq_elimEq_elimEq (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    elimEqGtSubMul l (aux36 γ D f) (aux36 γ D g) = aux36 γ D (elimEqGtSubMul l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [elimEqGtSubMul, OnePoint.elim_some, aux36, linForm_sub_eq_linForm, linForm_mul_eq_algebraMap, algebraMap_eq]

theorem zero_mul_add_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem ne_zero_or_elimZero (s : OnePoint k) : eq31 s ≠ 0 ∨ elimZeroEq3 s ≠ 0 := by
  cases s <;> simp [eq31, elimZeroEq3]

variable [DecidableEq k]

theorem smul_eq_div_one (s : OnePoint k) :
    γ • s = div2 (γ 1 0 * eq31 s + γ 1 1 * elimZeroEq3 s) (γ 0 0 * eq31 s + γ 0 1 * elimZeroEq3 s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [div2, eq31, elimZeroEq3]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [div2, eq31, elimZeroEq3]

theorem smul_div_eq_div {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • div2 x y = div2 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := ne_zero_and_eq_mul_div_and h
  rw [smul_eq_div_one, ← div_mul_eq_div hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem ne_zero_and_aux (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (aux36 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := ne_zero_and_eq_mul_div_and (zero_mul_add_zero γ (ne_zero_or_elimZero s)).symm
  rw [← smul_eq_div_one] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, linForm_aux_eq_linForm, val, ← linForm_mul_eq_pow, ← hx, ← hy]
  rfl

theorem ne_zero_and_aux_one_mulSum_smul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ aux36 γ 1 (mulSum (γ • b)) = C c * mulSum b := by
  obtain ⟨c, -, hc⟩ := ne_zero_and_aux γ b
  obtain ⟨e, he⟩ := eq_mul_mulSum (aux_natDegree_le2 γ 1 (mulSum (γ • b))) (by rw [hc, one_mulSum_eq_zero, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, aux_eq_zero_iff γ (natDegree_le_one _)] at he
  exact ne_zero29 _ he

theorem elimSub_smul_le_elimSub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    elimSubNatDegree (γ • b) D q ≤ elimSubNatDegree b D (aux36 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_elimSub_iff_exists hq h₀).mp (le_refl (elimSubNatDegree (γ • b) D q))
  obtain ⟨c, -, hc⟩ := ne_zero_and_aux_one_mulSum_smul γ b
  generalize elimSubNatDegree (γ • b) D q = m at hD hqr
  rw [le_elimSub_iff_exists (aux_natDegree_le2 γ D q) ((aux_eq_zero_iff γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * aux36 γ E r, hD, (natDegree_C_mul_le _ _).trans (aux_natDegree_le2 γ E r), ?_⟩
  rw [hqr, hD, aux_add_mul_eq γ (pow_natDegree_le2 (natDegree_le_one _) m) hr, aux_pow_eq_aux γ (natDegree_le_one _), hc,
    C_pow]
  ring

theorem elimSub_aux_eq_elimSub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    elimSubNatDegree b D (aux36 γ D q) = elimSubNatDegree (γ • b) D q := by
  refine le_antisymm ?_ (elimSub_smul_le_elimSub γ b hq h₀)
  have h := elimSub_smul_le_elimSub γ⁻¹ (γ • b) (aux_natDegree_le2 γ D q) ((aux_eq_zero_iff γ hq).not.mpr h₀)
  rwa [inv_smul_smul, aux_inv_aux_eq γ hq] at h

theorem maxNat_aux_maxNat_ne {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (maxNatDegreeDef f g) (aux36 γ (maxNatDegreeDef f g) f) s ≠ 0 ∨ val (maxNatDegreeDef f g) (aux36 γ (maxNatDegreeDef f g) g) s ≠ 0 := by
  obtain ⟨c, hc, h6⟩ := ne_zero_and_aux γ s
  rw [h6, h6]
  exact (maxNat_ne_zero_or h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem maxNat_aux_maxNat_aux {f g : k[X]} (h : IsCoprime f g) :
    maxNatDegreeDef (aux36 γ (maxNatDegreeDef f g) f) (aux36 γ (maxNatDegreeDef f g) g) = maxNatDegreeDef f g :=
  maxNat_eq (aux_natDegree_le2 _ _ _) (aux_natDegree_le2 _ _ _) (maxNat_aux_maxNat_ne γ h _)

theorem isCoprime_aux_maxNat_aux {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (aux36 γ (maxNatDegreeDef f g) f) (aux36 γ (maxNatDegreeDef f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, h8⟩ := ne_zero_and_aux_one_mulSum_smul γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at h8
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := maxNatDegreeDef u v + maxNatDegreeDef f g
  have dvdMulDerivative : aux36 γ (maxNatDegreeDef u v) u * aux36 γ (maxNatDegreeDef f g) f + aux36 γ (maxNatDegreeDef u v) v * aux36 γ (maxNatDegreeDef f g) g =
      (C c * mulSum s) ^ n := by
    rw [← aux_add_mul_eq γ (natDegree_le_maxNat2 u v) (natDegree_le_maxNat2 f g),
      ← aux_add_mul_eq γ (natDegree_le_maxNat u v) (natDegree_le_maxNat f g), ← h8,
      ← aux_pow_eq_aux γ (natDegree_le_one _), aux36, aux36, ← linForm_add_eq_linForm_add_linForm, huv]
    simp [aux36, mulSum, n]
  have field42 : ∀ q : k[X], val (maxNatDegreeDef f g) (aux36 γ (maxNatDegreeDef f g) q) s ≠ 0 →
      IsCoprime ((C c * mulSum s) ^ n) (aux36 γ (maxNatDegreeDef f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (isCoprime_mulSum (aux_natDegree_le2 _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * mulSum s) ^ n := dvdMulDerivative ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases maxNat_aux_maxNat_ne γ h s with hs | hs
  · exact (field42 f hs).isUnit_of_dvd' hz hf
  · exact (field42 g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem elimEq_natDegree_le_maxNat2 (l : OnePoint k) (f g : k[X]) : (elimEqGtSubMul l f g).natDegree ≤ maxNatDegreeDef f g := by
  cases l with
  | infty => exact natDegree_le_maxNat2 f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_le_maxNat f g) ((natDegree_C_mul_le _ _).trans (natDegree_le_maxNat2 f g)))

theorem mulAdd_aux_maxNat_aux (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    mulAdd_sub_one a b l (aux36 γ (maxNatDegreeDef f g) f) (aux36 γ (maxNatDegreeDef f g) g) = mulAdd_sub_one a (γ • b) l f g := by
  rw [mulAdd_sub_one, mulAdd_sub_one, maxNat_aux_maxNat_aux γ h, elimEq_eq_elimEq_elimEq]
  by_cases h₀ : elimEqGtSubMul l f g = 0
  · simp [aux_zero_eq_zero2, h₀]
  · simp [aux_eq_zero_iff γ (elimEq_natDegree_le_maxNat2 l f g), h₀, elimSub_aux_eq_elimSub γ b (elimEq_natDegree_le_maxNat2 l f g) h₀]

theorem elimDiv_aux_maxNat_aux {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    elimDivCoeff (aux36 γ (maxNatDegreeDef f g) f) (aux36 γ (maxNatDegreeDef f g) g) s = elimDivCoeff f g (γ • s) := by
  obtain ⟨c, hc, h6⟩ := ne_zero_and_aux γ s
  rw [elimDiv_eq_div_maxNat, elimDiv_eq_div_maxNat, maxNat_aux_maxNat_aux γ h, h6, h6, div_mul_eq_div (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem mul_add_mul_eq_mul_add_mul (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, linForm_add_eq_linForm_add_linForm, linForm_mul_eq_algebraMap, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem mul_add_mul_natDegree (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ maxNatDegreeDef f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (natDegree_le_maxNat f g))
    ((natDegree_C_mul_le _ _).trans (natDegree_le_maxNat2 f g))

omit [DecidableEq k] in
theorem maxNat_one_zero_mul {f g : k[X]} (h : IsCoprime f g) :
    maxNatDegreeDef (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = maxNatDegreeDef f g := by
  refine maxNat_eq (mul_add_mul_natDegree _ _ f g) (mul_add_mul_natDegree _ _ f g) ?_
  rw [mul_add_mul_eq_mul_add_mul, mul_add_mul_eq_mul_add_mul]
  exact (zero_mul_add_zero γ (maxNat_ne_zero_or h _).symm).symm

omit [DecidableEq k] in
theorem isCoprime_one_zero_mul {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have h9 : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * h9⟩

theorem ne_zero_and_elimEq (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    elimEqGtSubMul (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * elimEqGtSubMul l f g := by
  obtain ⟨c, hc, h8⟩ := ne_zero_and_aux_one_mulSum_smul γ l
  refine ⟨c, hc, ?_⟩
  have h := linForm_aux_eq_linForm γ 1 (mulSum (γ • l)) g f
  rw [h8, linForm_mul_eq_algebraMap, algebraMap_eq] at h
  rw [elimEq_eq_linForm_one, elimEq_eq_linForm_one, h]

theorem mulAdd_smul_one_zero (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    mulAdd_sub_one a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = mulAdd_sub_one a b l f g := by
  obtain ⟨c, hc, hl⟩ := ne_zero_and_elimEq γ l f g
  by_cases h₀ : elimEqGtSubMul l f g = 0 <;> simp [mulAdd_sub_one, maxNat_one_zero_mul γ h, hl, elimSub_mul_eq_elimSub b _ hc, hc, h₀]

theorem elimDiv_one_zero_mul {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    elimDivCoeff (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • elimDivCoeff f g s := by
  rw [elimDiv_eq_div_maxNat, elimDiv_eq_div_maxNat, maxNat_one_zero_mul γ h, mul_add_mul_eq_mul_add_mul, mul_add_mul_eq_mul_add_mul, smul_div_eq_div γ (maxNat_ne_zero_or h s)]

end CoreLib.ModP.NSAux22

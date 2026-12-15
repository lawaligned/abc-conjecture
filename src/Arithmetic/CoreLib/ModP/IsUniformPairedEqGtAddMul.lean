module

public import Arithmetic.CoreLib.ModP.ParMemStruct

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSGeneralPosition2
open MetricCone

section Struct13
variable {ι : Type} {n : ℕ}
def theorem3 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem theorem_add_theorem_eq (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : theorem3 (A + B) l m = theorem3 A l m + theorem3 B l m := by
  simp only [theorem3, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem le_theorem (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ theorem3 A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem theorem_eq_zero {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    theorem3 A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem theorem_single_eq_and (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    theorem3 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [theorem3, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem ge_zero_eq_add {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem mul_pow_add_pow_add_pow {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem aux89 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, theorem3 A l (m + i) ≤ theorem3 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := ge_zero_eq_add A (l, j) le_rfl
    have lt := (mul_pow_add_pow_add_pow h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, theorem_add_theorem_eq]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (le_theorem A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (theorem_eq_zero none)))
  obtain ⟨A', eA, a₁, a₂⟩ := ge_zero_eq_add A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := ge_zero_eq_add B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((mul_pow_add_pow_add_pow a₁ a₂).2 hq (min_eq_left hle)) (mul_pow_add_pow_add_pow b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (mul_pow_add_pow_add_pow a₁ a₂).1 ((mul_pow_add_pow_add_pow b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, theorem_add_theorem_eq, theorem_add_theorem_eq, theorem_single_eq_and, theorem_single_eq_and] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (theorem_eq_zero fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end Struct13

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def Struct49 (κ : ZMod (p ^ n)) (x y : OmegaImpZMod W n) : Prop :=
  ∀ E E', IsUniform (paired E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem isUniform_eq_gt4 {E E' : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsUniform (paired (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := isUniform_paired_iff_isUniform.1 hE
  have := ind.eq_gt h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact isUniform_paired_iff_isUniform.2 ⟨this.1, h', this.2⟩
theorem isUniform_paired_eq_gt_add_mul {E E' : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E E')) (κ : ZMod (p ^ n)) :
    IsUniform (paired (fun ω => E ω + κ * E' ω) E') := by simpa using isUniform_eq_gt4 hE 1 κ

theorem Struct49.smul {κ : ZMod (p ^ n)} {x y : OmegaImpZMod W n} (h : Struct49 κ x y) (t : ℝ≥0) :
    Struct49 κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← smul_eq_smul, h E E' hE, smul_eq_smul]
theorem Struct49.mul {κ : ZMod (p ^ n)} {x y : OmegaImpZMod W n} (h : Struct49 κ x y) (χ : ZMod (p ^ n)) : Struct49 (κ * χ) x y := by
  have nat : ∀ m : ℕ, Struct49 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (isUniform_paired_eq_gt_add_mul hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem Struct49.congr {κ : ZMod (p ^ n)} {x y x' y' : OmegaImpZMod W n} (h : Struct49 κ x y) (hx : ∀ E, IsUniform E → x' E = x E)
    (hy : ∀ E, IsUniform E → y' E = y E) : Struct49 κ x' y' := fun E E' hE => by
  rw [hx _ (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add_mul hE κ)).1, hx _ (isUniform_paired_iff_isUniform.1 hE).1, hy _ (isUniform_paired_iff_isUniform.1 hE).2.1,
    h E E' hE]
theorem struct_one_iff {x y : OmegaImpZMod W n} : Struct49 1 x y ↔ Le x y := by simp only [Struct49, Le, one_mul]

theorem struct_zMod_pow_mul {l : ℝ} (T : Zero3 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (struct_one_iff.2 (T.field126 j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using Struct49.mul (κ := p) (T.ltIsUniformPairedImp j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, Zero3 D n η l) (h : ParMemStruct p η Λ)
include h
omit T in
theorem eq532 {T : ∀ l : Λ, Zero3 D n η l} {E E' : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E E')) {x x' y y' : W.M.F}
    (hx : x ∈ cone2 T E) (hx' : x' ∈ cone2 T E) (hy : y ∈ cone2 T E') (hy' : y' ∈ cone2 T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  exact (dist_pow_eq_dist4 ind (inPolar_and_dependsOnRV h₁ h hx).1 (inPolar_and_dependsOnRV h₁ h hx').1
    (inPolar_and_dependsOnRV h₁ h ((zeroMem_cone2 T h₁ h).box _ hx _ hx')).1 (inPolar_and_dependsOnRV h₁ h hx).2 (inPolar_and_dependsOnRV h₁ h hx').2
    (inPolar_and_dependsOnRV h₂ h hy).2 (inPolar_and_dependsOnRV h₂ h hy').2).2.2.symm

open Classical in
theorem struct_zMod_pow_mul_bigSum (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, theorem3 A l (m + i) ≤ theorem3 B l m) :
    Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (bigSumUnivFinEqGt T A) (bigSumUnivFinEqGt T B) := by
  have single : ∀ l j t E, IsUniform E → bigSumUnivFinEqGt T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [eqGt_single_eq_smul T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine aux89 (P := fun A B => Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (bigSumUnivFinEqGt T A) (bigSumUnivFinEqGt T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [zero_eq_zero7, zero_eq_zero7]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have h6 := isUniform_paired_eq_gt_add_mul hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := mem62 T
    rw [add_eq_add T (isUniform_paired_iff_isUniform.1 h6).1 h, add_eq_add T (isUniform_paired_iff_isUniform.1 hE).1 h,
      add_eq_add T (isUniform_paired_iff_isUniform.1 hE).2.1 h, eq532 h h6 (m _ _) (m _ _) (m _ _) (m _ _),
      eq532 h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((struct_zMod_pow_mul (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [zero_eq_zero7, (T l).zeroEqZero, MetricCone.smul_zero_eq_zero]
  · exact ((struct_zMod_pow_mul (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem bigSum2 (a : Λ × Fin n → ℝ≥0) : Le (bigSumUnivFinEqGt T a) (bigSumUnivFinEqGt T a) := by
  simpa [struct_one_iff] using struct_zMod_pow_mul_bigSum T h 0 1 (A := a) fun _ _ => le_rfl

private def addOneEq (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem bigSum_addOne_eq_smul (ϱ : ℝ≥0) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) :
    bigSumUnivFinEqGt T (addOneEq Λ n ϱ) E = ϱ • bigSum Finset.univ fun l => (T l).G n E := by
  have flat := zeroMem_cone2 T hE h
  rw [bigSumUnivFinEqGt, flat.bigSum_univ_eq_bigSum_univ_eq_gt fun q => flat.smul _ _ (aux492 T E q.1 q.2.2), smul_bigSum_eq_bigSum_eq_gt_smul]
  refine bigSum_eq_bigSum4 fun l _ => ?_
  cases n with
  | zero => rw [(T l).zeroEqZero, MetricCone.smul_zero_eq_zero, Finset.univ_eq_empty, bigSum_empty_eq_zero]
  | succ m =>
    rw [flat.bigSum_eq3 (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (aux492 T E l (Fin.last m).2))
      fun j _ e => by rw [addOneEq, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), MetricCone.zero_ge_zero_smul]]
    simp [addOneEq]

theorem bigSum_eq_gt_smul (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (bigSumUnivFinEqGt T a) fun E => ϱ • ofRV W E := fun E E' hE => by
  have h₂ := (isUniform_paired_iff_isUniform.1 hE).2.1
  have top : bigSumUnivFinEqGt T a (fun ω => E ω + E' ω) ⊞₂ bigSumUnivFinEqGt T (addOneEq Λ n ϱ) E' =
      bigSumUnivFinEqGt T a E ⊞₂ bigSumUnivFinEqGt T (addOneEq Λ n ϱ) E' := by
    refine struct_one_iff.1 ?_ E E' hE
    simpa using struct_zMod_pow_mul_bigSum T h 0 1 (A := a) (B := addOneEq Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (theorem_eq_zero fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := le_theorem (addOneEq Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [addOneEq, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, IsUniform (paired L E') → bigSumUnivFinEqGt T a L ⊞₂ ϱ • ofRV W E' =
      (bigSumUnivFinEqGt T a L ⊞₂ bigSumUnivFinEqGt T (addOneEq Λ n ϱ) E') ⊞₂ ϱ • eqGtOneSubSum D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := isUniform_paired_iff_isUniform.1 hL
    have mem := inPolar_and_dependsOnRV h₁ h (mem62 T L a)
    rw [← bigSum_univ_eq_gt_eqGt_eq_ofRV T h₂ h, smul_eq_smul, ← bigSum_addOne_eq_smul T h ϱ h₂]
    exact (dist_eq_dist_and_eq ind mem.1 mem.2 (inPolar_and_dependsOnRV h₂ h (mem62 T E' _)).2
      ((zeroZero_abs_dependsOnRV_and E').1.smul ϱ _ (dependsOnRV3 h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using isUniform_paired_eq_gt_add_mul hE 1), top]

end CoreLib.ModP.NSGeneralPosition2

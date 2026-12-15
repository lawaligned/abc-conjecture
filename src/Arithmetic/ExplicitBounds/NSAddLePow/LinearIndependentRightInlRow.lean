import Arithmetic.ExplicitBounds.NSAddLePow.PowMulAddFactorialPow

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Arithmetic2 MvPolynomial NumberField

private lemma le_addFactorial (d : ℕ) : 6 ≤ addFactorialPow d := by
  unfold addFactorialPow
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma mul_pow_le_addFactorial (d : ℕ) : 16 * d ^ 2 ≤ addFactorialPow d := by
  unfold addFactorialPow
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma addFactorial_le_pow_mul (d : ℕ) : addFactorialPow d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold addFactorialPow
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma mul_addFactorial_add_one (d L : ℕ) :
    4 * (addFactorialPow d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : addFactorialPow d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := addFactorial_le_pow_mul d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (addFactorialPow d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma mul_add_mul_add_mul_pow_add (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h8 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h9 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h8; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma add_le_powMul (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ powMulAddFactorialPow d n L ∧ 4 * (n + 2) * addFactorialPow d ≤ powMulAddFactorialPow d n L := by
  have hC := le_addFactorial d
  unfold powMulAddFactorialPow powMulAddOnePow
  have hA : addFactorialPow d ≤ (addFactorialPow d ^ 3 + 1) ^ 3 :=
    calc addFactorialPow d ≤ addFactorialPow d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ addFactorialPow d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (addFactorialPow d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (addFactorialPow d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (addFactorialPow d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * addFactorialPow d ≤ 10 ^ 12 * addFactorialPow d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * addFactorialPow d)]
      _ ≤ 10 ^ 12 * (addFactorialPow d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma add_mul_add_one_le_add_pow (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma mul_add_mul_add2 {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma mul_le_pow5 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma pred17 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : NSEq.Pred11 X b P) : NSEq.Pred11 X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma logPlus_coeff_le_mul {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : ExplicitBounds2.sumMemSupportCoeffNatAbs H ≤ X ^ κ) : Arithmetic2.logPlus (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ ExplicitBounds2.sumMemSupportCoeffNatAbs H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold Arithmetic2.logPlus
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma mul_le21 {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma mul_add_one_mul_add_one_add {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (tendstoAtTop : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have h8 : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left h8 hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have h9 : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma mul_add_mul_le_and_one_le {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (tendstoAtTop : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have x2 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h8 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma div_mul_add_le {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h6 : 0 ≤ J) (fn94 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h8 : 0 ≤ A := le_trans (div_nonneg h6 (by positivity)) fn94
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h8 hs1
  have h9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h10 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma sum_le_pow_mul {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (arg18 : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (tendstoAtTop : 1 ≤ J) (hl : 0 ≤ l)
    (h8 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have h9 : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h10 : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := mul_le21 h8 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := arg18 i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at h9
        exact mul_le_mul_of_nonneg_right h10 h9
    _ ≤ (C : ℝ) ^ 3 * J := mul_add_one_mul_add_one_add hC' (by positivity) hD' tendstoAtTop (by linarith)

private lemma mul_le22 {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (h8 : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := mul_le21 h8 hl hT

private lemma sum_left_mul_right {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma sum_rightInl_mul_left {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, rightInlAdd S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, rightInlAdd S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold rightInlAdd
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_left_mul_right]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma linearIndependent_rightInl_row {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (rightInlAdd S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * rightInlAdd S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, rightInlAdd S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [sum_rightInl_mul_left]
    _ = ∑ l, (∑ c, g c * rightInlAdd S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem finImp19 : FinImpImpFinImp := by
  intro x2 x3 x4 h8 x5 x6 x7 d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL x8 x9
  have x10 := le_addFactorial d
  have x11 := mul_pow_le_addFactorial d
  have hbase := mul_addFactorial_add_one d L
  have x12 := mul_add_mul_add_mul_pow_add d L
  obtain ⟨x13, x14⟩ := add_le_powMul d n L
  have hX1 : 1 ≤ X := by omega
  have h9 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := h9.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have h10 : 1 ≤ 2 ^ 2 ^ powMulAddFactorialPow d n L := Nat.one_le_two_pow
  have h11 : (4 * (addFactorialPow d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ powMulAddFactorialPow d n L :=
    calc (4 * (addFactorialPow d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ x12)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ powMulAddFactorialPow d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h14 : (m + 2) * 2 ^ 2 ^ powMulAddFactorialPow d n L ≤ (m + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L := by
    have := add_mul_add_one_le_add_pow m (2 ^ 2 ^ powMulAddFactorialPow d n L - 1)
    rwa [Nat.sub_add_cancel h10] at this
  have h15 : m * (4 * (addFactorialPow d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) h11) h14
  have h16 : 2 ^ 2 ^ powMulAddFactorialPow d n L ≤ (m + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) h14
  have h17 : 4 * (n + 2) * addFactorialPow d ≤ (m + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L :=
    le_trans (le_trans x14 (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) h16
  have h18 : 4 * (addFactorialPow d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (h11.trans h16))
    exact mul_add_mul_add2 (by omega)
  have h19 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have h20 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h6 : 0 ≤ AbcStatement2.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h19) x9
  obtain ⟨hJC, hJ1⟩ := mul_add_mul_le_and_one_le x10 h17 h20 x9
  by_cases hz : ∃ i, S.fn150 i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact h10, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [Arithmetic2.logPlus, h6]
  simp only [not_exists] at hz
  obtain ⟨S', h22, x15⟩ := x2 X (2 ^ 2 ^ L) s r d (NSEq.coeff2 d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.fn150 (pderiv c P) * fn80 S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.fn150).toRingHom (fn80 S' i) with hw
  have e3 : EqnEval₂Aeval S' w := fun i => ⟨x15 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (x15 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, x16⟩ := x6 d
  rcases x3 X _ (addFactorialPow d) s r d N (NSEq.coeff2 d x₀) S' w ξ hX hsr hdb e3 hξ with
      hrel | x17
  ·
    obtain ⟨H, x18, ⟨h24, x19⟩, x20⟩ := hrel
    rw [← h22]
    refine ⟨H, x18, ⟨h24.trans h11, fun a => ?_⟩, x20⟩
    exact mul_le22 (logPlus_coeff_le_mul H a hX1 x19) h15 h19 x9
  ·
    have hG := x16 F x₀ s (Matrix.of (rightInlAdd S' w)) hd hx0 hx1
      (linearIndependent_rightInl_row S' w) x17
    have hnz : ∀ i, S'.fn150 i ≠ 0 := by rw [h22]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', x21, hρ, x22, hx, htan, x23, hxf, hxP⟩ :=
      x4 X _ (addFactorialPow d) s r d N (NSEq.coeff2 d x₀) S' w ξ hX hsr hdb e3 hξ hnz
    have hle : AbcStatement2.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - addFactorialPow d :=
      div_mul_add_le hs h6 x8 hJC
    have hG' : ExistsFinsetPrimes x V (AbcStatement2.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine x5 (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (NSEq.coeff2 d x₀) (ξ i) ≠ 0} =>
          aeval (NSEq.coeff2 d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (NSEq.coeff2 d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (NSEq.coeff2 d x₀) (pderiv l (ξ i)) * Matrix.of (rightInlAdd S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have arg18 : ∀ l, Height.logHeight₁ (x l) ≤
        ((addFactorialPow d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (AbcStatement2.ht x₀ + 1) +
          ((addFactorialPow d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, x24, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact h8 X _ _ d F x₀ P hd hX x24 hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * addFactorialPow d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := sum_le_pow_mul (fun l => Height.logHeight₁ (x l)) arg18 hcard
        (by omega) x11 hJ1 h19 h18 x9
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ addFactorialPow d ^ 3 := by
      have : 2 * addFactorialPow d ≤ addFactorialPow d ^ 3 := mul_le_pow5 (by omega)
      have h2 : s + r' ≤ 2 * addFactorialPow d := by simpa using hcard
      omega
    have h25 : ∀ i, NSEq.Pred11 X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨pred17 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) x12)) (hρ i).1, (hρ i).2⟩
    have hrel := x7 (addFactorialPow d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (AbcStatement2.ht x₀) hs hr' hsK hX h25 x22 hx htan x9 hsum hG'
    have e : (fun i => x (.inl i)) = S.fn150 := funext fun i => (x23 i).trans (congrFun h22 i)
    rw [e] at hrel
    exact hrel

end ExplicitBounds2.NS393.NSAddLePow

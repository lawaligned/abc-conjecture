module

public import Arithmetic.CoreLib.Networks.NonnegZeroLeMonoImp
public import Arithmetic.CoreLib.Networks.EqInrAndSumIsNe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def eqEq (B J : Type) (R : Struct33 P₀) : Struct25 (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, fn2.defTensorProdEq B R.T, Sum.inl ∘ R.y⟩

structure Struct64 (F : ImpZeroImp P₀) (𝒲 : Set (Struct25 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : Struct33 P₀, R.T ≠ 0 → (eqEq B J R).Le w.1 → F.val R ≤ w.2

def absExistsStruct (F : ImpZeroImp P₀) (G : ℝ) (𝒲 : Set (Struct25 (P₀ ⊕ J) B × ℝ)) (U : Struct25 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : Struct33 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (eqEq B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def fn7 (F : ImpZeroImp P₀) (G : ℝ) (𝒲 : Set (Struct25 (P₀ ⊕ J) B × ℝ)) (U : Struct25 (P₀ ⊕ J) B) : ℝ := sSup (absExistsStruct F G 𝒲 U)

theorem eq_defTensor {V : Type} {X : V → Type} (T : fn2 B Unit Unit V X) : T = fn2.defTensorProdEq B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem eqGt_sum_mem_eq {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → fn2 B Z W V X) (U : fn2 B Z' W' V' X') : eqGtOne2 (∑ i ∈ s, T i) U = ∑ i ∈ s, eqGtOne2 (T i) U := by
  funext z w x; simp only [eqGtOne2, fn169, Finset.sum_apply, sum_mul]

theorem eqGt_add_eq_eqGt_add_eqGt {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : fn2 B Z W V X)
    (U : fn2 B Z' W' V' X') : eqGtOne2 (S + T) U = eqGtOne2 S U + eqGtOne2 T U := by
  funext z w x; simp only [eqGtOne2, fn169, Pi.add_apply, add_mul]

variable {F : ImpZeroImp P₀} {𝒲 : Set (Struct25 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h6 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (s3 : Struct64 F 𝒲)

theorem zero_le35 (U : Struct25 (P₀ ⊕ J) B) : 0 ≤ fn7 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem aux338 {U : Struct25 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : Struct33 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (eqEq B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : fn7 F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ h6 hG s3

theorem bddAbove_absExists (U : Struct25 (P₀ ⊕ J) B) : BddAbove (absExistsStruct F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : Eq16 (fn2.defTensorProdEq B R.T) (Sum.inl ∘ R.y) (eqGtOne2 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [eq_sum_one U.T, eqGt_sum_mem_eq] at H'
  obtain ⟨S, hS, H'⟩ := H'.eq_sum
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.sum_le7 (fun i => S i default default) R.y (s := w.2) (fun i hi => s3.bound w hw
    (defSumLogStruct (S i default default) R.y) hi (Struct25.Le.trans (T := U.fn288 (fn22 i _) * w.1) (by
      have := H' i
      rwa [eq_defTensor (S i)] at this) (((U.one18 i _).mul17 _).trans w.1.one_mul3))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h6]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem exp_div_mul_exp {U : Struct25 (P₀ ⊕ J) B} (R : Struct33 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (eqEq B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ fn7 F G 𝒲 U :=
  le_csSup (bddAbove_absExists p₀ h6 hG s3 U) ⟨R, w, hw, h0, H, rfl⟩

theorem nonnegZero3 : NonnegZeroLeMonoImp (fn7 F G 𝒲) where
  nonneg := zero_le35
  mono S T h := aux338 (zero_le35 T) fun R w hw h0 H => exp_div_mul_exp p₀ h6 hG s3 R hw h0 (H.trans (h.mul17 _))
  add S T T' := by
    refine aux338 (add_nonneg (zero_le35 _) (zero_le35 _)) fun R w hw h0 H => ?_
    have H' : Eq16 (fn2.defTensorProdEq B R.T) (Sum.inl ∘ R.y) (eqGtOne2 (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [eqGt_add_eq_eqGt_add_eqGt] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.eq_add_and_y''
    rw [eq_defTensor R₁] at H₁
    rw [eq_defTensor R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => exp_div_mul_exp p₀ h6 hG s3 (U := S.fn288 T) (defSumLogStruct (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => exp_div_mul_exp p₀ h6 hG s3 (U := S.fn288 T') (defSumLogStruct (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (defSumLogStruct (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (defSumLogStruct T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (zero_le35 _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (zero_le35 _)
    have := mul_le_mul_of_nonneg_right (F.exp_defSum_add_div _ _ R.y (hG _ _) h6 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem one_eq_one2 : fn7 F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (aux338 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [s3.bound w hw R h0 (H.trans w.1.one_mul3)]) h6.le
  · obtain ⟨w, hw, h0, hs⟩ := s3.one
    have H := (Struct25.one_le15 h0).trans w.1.one_mul2
    refine le_trans ?_ (exp_div_mul_exp p₀ h6 hG s3 (defSumLogStruct (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (Eq16.trans
        (Eq16.aux40 (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.zero_le29 _) h6.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) h6.le))

theorem eqEq_mul_le_exp (A : Struct33 P₀) (U : Struct25 (P₀ ⊕ J) B) :
    fn7 F G 𝒲 (eqEq B J A * U) ≤ Real.exp (F.val A / G) * fn7 F G 𝒲 U := by
  refine aux338 (mul_nonneg (Real.exp_pos _).le (zero_le35 _)) fun R w hw h0 H => ?_
  obtain ⟨R', x2, H', hle⟩ := ne_zero_and_defTensor F p₀ (H.trans (Struct25.mul15 ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_div_mul_exp p₀ h6 hG s3 (defSumLogStruct R' _) hw x2 H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h6.le)) (Real.exp_pos _).le

theorem exp_div_mul_le (A : Struct33 P₀) (hA : A.T ≠ 0) (U : Struct25 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * fn7 F G 𝒲 U ≤ fn7 F G 𝒲 (eqEq B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine aux338 (div_nonneg (zero_le35 _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (eqEq B J (defSumLogStruct (fn169 A.T R.T) (Sum.elim A.y R.y))).Le (eqEq B J A * eqEq B J R) :=
    Eq16.aux40 (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := exp_div_mul_exp p₀ h6 hG s3 _ hw (ne_zero21 hA h0) (H'.trans ((H.mul23 _).trans (Struct25.mul21 ..)))
  rwa [defSum_elim_eq_defSum F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem one_mul_le_exp {w} (hw : w ∈ 𝒲) (U : Struct25 (P₀ ⊕ J) B) :
    fn7 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * fn7 F G 𝒲 U := by
  refine aux338 (mul_nonneg (Real.exp_pos _).le (zero_le35 _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := s3.mul w hw w' hw'
  have := exp_div_mul_exp p₀ h6 hG s3 R hw'' h0
    (H.trans ((Struct25.mul15 ..).trans ((Struct25.mul20 ..).trans (H'.mul23 U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) h6.le))
    (Real.exp_pos _).le

theorem of_exists7 : ∃ ψ : ImpFintypeDecidableEq (P₀ ⊕ J) B G, ψ.ImpFintypeDecidableEqFintypeImp F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := nonnegZero3 p₀ h6 hG s3
  have h1 : ∀ U, fn7 F G 𝒲 (1 * U) = fn7 F G 𝒲 U := fun U => hm.congr U.one_mul3 U.one_mul2
  let R : Set (ℝ × Struct25 (P₀ ⊕ J) B × ℝ × Struct25 (P₀ ⊕ J) B) := {r |
    (∃ A : Struct33 P₀, r = (1, eqEq B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : Struct33 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, eqEq B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, h8⟩ := (cone_struct_eq_gt.zero3 R).eq6 (f := fn7 F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [eqEq_mul_le_exp p₀ h6 hG s3 A U, exp_div_mul_le p₀ h6 hG s3 A hA U, one_mul_le_exp p₀ h6 hG s3 hw U]⟩
    (one_eq_one2 p₀ h6 hG s3)
  obtain ⟨ψ, hψ⟩ := eq_mul_log h6 hg g1 h8
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, defTensor_zero_imp_eq, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨defSumLogStruct T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨defSumLogStruct T y, h0, rfl⟩)) 1
    simp only [h8, g1, one_mul, mul_one] at a b
    refine (hψ (eqEq B J (defSumLogStruct T y)) (defTensor_ne_zero_iff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ h6.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [h8, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ NonnegZeroLeMonoImp.mono hg _ _ (Struct25.one_le15 h0))
    rw [hψ _ h0, ← le_div_iff₀' h6, Real.log_le_iff_le_exp hp]
    exact a

end CoreLib.Networks.NSEq3

module

public import Arithmetic.CoreLib.Networks.PadicNormLePow
import Arithmetic.CoreLib.Networks.Lemmas6
import Arithmetic.CoreLib.Networks.Lemmas5
import Arithmetic.CoreLib.Networks.PolynomialLeSumTensorProd
import Arithmetic.CoreLib.Networks.SumProdMap

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem FinImpFinsetFinImp.eq85 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → FinImpFinsetFinImp V) :
    ∃ w : FinImpFinsetFinImp V, ExistsImpAndExistsImpTheoremImp w.fn161 (aux3 fun i => (z i).fn161) := ExistsFinImpExistsImp.aux3 fun i => .fn161 (z i)

section cl
variable {F : ImpZeroImp P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h6 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h6

set_option linter.unusedSectionVars false

theorem le216 (hT : Integral T) (h0 : T ≠ 0) : absExistsZero F ℓ G T y ≤ F.val (defSumLogStruct T y) := by
  have := Fact.mk hℓ
  refine ExistsFinImp3.le216 h6 ?_ h0 one_pos
  simpa [F.pow] using ExistsFinImp3.eq17 (F := F) (G := G) (y := y) (PadicNormLePow.padicNorm_zero (ℓ := ℓ) (hT.powerOf 1))

theorem aux333 (h : ExistsImpEqGtDef S T) (h0 : S ≠ 0) : absExistsZero F ℓ G S y ≤ absExistsZero F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := zero_lt_and_existsFin h6 (h.eq52.ne_zero14 h0) ha
  exact (hd.aux286 h6 (h.powerOf n)).le216 h6 h0 hn

theorem absExists_tensorProd_le_absExists (hS : S ≠ 0) (hT : T ≠ 0) : absExistsZero F ℓ G (tensorProd S T) y ≤ absExistsZero F ℓ G S y + absExistsZero F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((existsFin_powerOf_mul h6 hS ha).and (existsFin_powerOf_mul h6 hT hb))).exists
  exact ExistsFinImp3.le216 h6 (mul_add (n : ℝ) a b ▸ (h1.tensorProd h6 h2).aux286 h6 (powerOf_tensorProd_powerOf S T n).1) (tensorProd_ne_zero hS hT) hn

theorem absExists_powerOf_eq_mul (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : absExistsZero F ℓ G (powerOf n T) y = n * absExistsZero F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := zero_lt_and_existsFin h6 h0 ha
    refine ExistsFinImp3.le216 h6 ?_ (powerOf_ne_zero h0 n) hm
    rw [mul_left_comm]
    exact (hd.powerOf h6 n).aux286 h6
      (ExistsImpEqGtDef.sub' (T := powerOf n (powerOf m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := zero_lt_and_existsFin h6 (powerOf_ne_zero h0 n) ha
    have := (hd.aux286 h6 (existsImp_powerOf_mul_powerOf T m n).1).mul_absExists_le h6 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem absExists_smul_le_absExists (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    absExistsZero F ℓ G (c • T) y ≤ absExistsZero F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := zero_lt_and_existsFin h6 h0 ha
  refine ExistsFinImp3.le216 h6 ?_ (smul_ne_zero hc h0) hn
  rw [show powerOf n (c • T) = c ^ n • powerOf n T from funext fun _ => by simp [powerOf, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul h6 (c ^ n)

theorem absExists_smul_eq_absExists (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : absExistsZero F ℓ G (c • T) y = absExistsZero F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (absExists_smul_le_absExists hℓ hG h6 h0 hc) ?_
  have := absExists_smul_le_absExists hℓ hG h6 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem absExists_le_absExists {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : LeSumEqGt A e S T) (h0 : S ≠ 0) :
    absExistsZero F ℓ G S y ≤ absExistsZero F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := zero_lt_and_existsFin h6 (h.ne_zero14 h0) ha
  have := hd.absExists_le hG h6 (h.powerOf n) (powerOf_ne_zero h0 n)
  rw [absExists_powerOf_eq_mul hℓ hG h6 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem imp_integral_and_exists_sub (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, powerOf n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (defSumLogStruct T y) - absExistsZero F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (defSumLogStruct U y) ≤ n * F.val (defSumLogStruct T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [existsFin_powerOf_mul (F := F) (ℓ := ℓ) (y := y) h6 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, fn94⟩ :=
    hn.imp_integral_and_exists_sub hG h6 (hT.powerOf n) (n * (F.val (defSumLogStruct T y) - absExistsZero F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (fn94 h).trans_eq (by ring)⟩

private theorem absExists_tensorProd_le_absExists_tensorProd (hS : S ≠ 0) (hT : T ≠ 0) (hU : ExistsFinImpExistsImp U) :
    absExistsZero F ℓ G (tensorProd S (tensorProd T U)) y ≤ absExistsZero F ℓ G (tensorProd S T) y + F.val (defSumLogStruct U y) :=
  (aux333 hℓ hG h6 (existsImp_tensorProd4 S T U).2 (tensorProd_ne_zero hS (tensorProd_ne_zero hT hU.ne_zero14))).trans
    ((absExists_tensorProd_le_absExists hℓ hG h6 (tensorProd_ne_zero hS hT) hU.ne_zero14).trans
      (add_le_add le_rfl (le216 hℓ hG h6 hU.integral3 hU.ne_zero14)))

omit hℓ hG h6 in
private theorem le_sInf {a : ℝ} (h : ∀ z : FinImpFinsetFinImp V, a ≤ absExistsZero F ℓ G (tensorProd T z.fn161) y - F.val (defSumLogStruct z.fn161 y)) :
    a ≤ sInfAbsExistsFinImpEq F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem absExists_tensorProd_sub_defSum {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfAbsExistsFinImpEq F ℓ G (T i) y < s) :
    ∃ w : FinImpFinsetFinImp V, ∀ i, T i ≠ 0 → absExistsZero F ℓ G (tensorProd (T i) w.fn161) y - F.val (defSumLogStruct w.fn161 y) < s := by
  let d (i : ι) (z : FinImpFinsetFinImp V) : ℝ := absExistsZero F ℓ G (tensorProd (T i) z.fn161) y - F.val (defSumLogStruct z.fn161 y)
  have hz (i : ι) : ∃ z : FinImpFinsetFinImp V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (le_sInf fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : FinImpFinsetFinImp V} (hw : ExistsImpAndExistsImpTheoremImp w.fn161 (tensorProd z.fn161 z'.fn161)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := aux333 hℓ hG h6 ((ExistsImpEqGtDef.aux37 (T i)).tensorProd hw.1) (tensorProd_ne_zero hi w.ne_zero47)
    have h2 := absExists_tensorProd_le_absExists_tensorProd hℓ hG h6 hi z.ne_zero47 (.fn161 z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.ne_zero47 z'.ne_zero47)
    simp only [d]
    linarith
  have : IsTrans (FinImpFinsetFinImp V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (FinImpFinsetFinImp V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : FinImpFinsetFinImp V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (ExistsFinImpExistsImp.fn161 z).tensorProd (.fn161 z')
    ⟨w, key hw, key ⟨hw.1.trans (existsImp_tensorProd2 _ _).1, (existsImp_tensorProd2 _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : Struct8 F ℓ G y)
include ht

theorem sInf_le_absExists_tensorProd (h0 : T ≠ 0) (z : FinImpFinsetFinImp V) :
    sInfAbsExistsFinImpEq F ℓ G T y ≤ absExistsZero F ℓ G (tensorProd T z.fn161) y - F.val (defSumLogStruct z.fn161 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := aux333 hℓ hG h6 (S := T x • w.fn161) (T := tensorProd T w.fn161) (ExistsImpEqGtDef.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.ne_zero47)
  rw [absExists_smul_eq_absExists hℓ hG h6 w.ne_zero47 hx] at h
  linarith [ht w]

private theorem sInf_le_absExists_tensorProd_sub_defSum (h0 : T ≠ 0) (hU : ExistsFinImpExistsImp U) :
    sInfAbsExistsFinImpEq F ℓ G T y ≤ absExistsZero F ℓ G (tensorProd T U) y - F.val (defSumLogStruct U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (sInf_le_absExists_tensorProd hℓ hG h6 ht h0 w).trans
    (sub_le_sub_right (aux333 hℓ hG h6 ((ExistsImpEqGtDef.aux37 T).tensorProd hw.1) (tensorProd_ne_zero h0 w.ne_zero47)) _)

theorem sInf_le_defSum (hT : Integral T) (h0 : T ≠ 0) : sInfAbsExistsFinImpEq F ℓ G T y ≤ F.val (defSumLogStruct T y) := by
  let z : FinImpFinsetFinImp V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := le216 hℓ hG h6 (hT.tensorProd z.integral3) (tensorProd_ne_zero h0 z.ne_zero47)
  rw [F.mul _ _ y h0 z.ne_zero47] at h
  linarith [sInf_le_absExists_tensorProd hℓ hG h6 ht h0 z]

theorem sInf_smul_eq_sInf (h0 : T ≠ 0) : sInfAbsExistsFinImpEq F ℓ G ((ℓ : ℚ) • T) y = sInfAbsExistsFinImpEq F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : FinImpFinsetFinImp V) : absExistsZero F ℓ G (tensorProd ((ℓ : ℚ) • T) z.fn161) y = absExistsZero F ℓ G (tensorProd T z.fn161) y - 1 := by
    rw [show tensorProd ((ℓ : ℚ) • T) z.fn161 = (ℓ : ℚ) • tensorProd T z.fn161 from funext fun _ => mul_assoc _ _ _,
      absExists_smul_eq_absExists hℓ hG h6 (tensorProd_ne_zero h0 z.ne_zero47) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (le_sInf fun z => ?_)) (le_sInf fun z => ?_)
  · linarith [sInf_le_absExists_tensorProd hℓ hG h6 ht (smul_ne_zero hc h0) z, key z]
  · linarith [sInf_le_absExists_tensorProd hℓ hG h6 ht h0 z, key z]

theorem sInf_le_sInf2 (h : ExistsImpEqGtDef S T) (h0 : S ≠ 0) : sInfAbsExistsFinImpEq F ℓ G S y ≤ sInfAbsExistsFinImpEq F ℓ G T y :=
  le_sInf fun z => (sInf_le_absExists_tensorProd hℓ hG h6 ht h0 z).trans
    (sub_le_sub_right (aux333 hℓ hG h6 (h.tensorProd (ExistsImpEqGtDef.aux37 _)) (tensorProd_ne_zero h0 z.ne_zero47)) _)

theorem sInf_tensorProd_le_sInf (hS : S ≠ 0) (hT : T ≠ 0) :
    sInfAbsExistsFinImpEq F ℓ G (tensorProd S T) y ≤ sInfAbsExistsFinImpEq F ℓ G S y + sInfAbsExistsFinImpEq F ℓ G T y := by
  refine sub_le_iff_le_add.1 (le_sInf fun z => sub_le_comm.1 (le_sInf fun w => ?_))
  have h1 := sInf_le_absExists_tensorProd_sub_defSum hℓ hG h6 ht (tensorProd_ne_zero hS hT) ((ExistsFinImpExistsImp.fn161 z).tensorProd (.fn161 w))
  have h2 := aux333 hℓ hG h6 (S := tensorProd (tensorProd S T) (tensorProd z.fn161 w.fn161)) (T := tensorProd (tensorProd S z.fn161) (tensorProd T w.fn161))
    (ExistsImpEqGtDef.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (tensorProd_ne_zero (tensorProd_ne_zero hS hT) (tensorProd_ne_zero z.ne_zero47 w.ne_zero47))
  have h3 := absExists_tensorProd_le_absExists hℓ hG h6 (tensorProd_ne_zero hS z.ne_zero47) (tensorProd_ne_zero hT w.ne_zero47)
  rw [F.mul _ _ y z.ne_zero47 w.ne_zero47] at h1
  linarith

theorem sInf_powerOf_eq_mul (n : ℕ) (h0 : T ≠ 0) : sInfAbsExistsFinImpEq F ℓ G (powerOf n T) y = n * sInfAbsExistsFinImpEq F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (le_sInf fun z => sub_nonneg.2 ((ht z).trans (aux333 hℓ hG h6 ?_ z.ne_zero47)))
    · simpa [F.pow] using sInf_le_defSum hℓ hG h6 ht (T := powerOf 0 T) (fun _ => ⟨1, by simp [powerOf]⟩) (powerOf_ne_zero h0 0)
    · exact ExistsImpEqGtDef.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorProd, powerOf]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : FinImpFinsetFinImp V) := absExists_powerOf_eq_mul hℓ hG h6 (tensorProd_ne_zero h0 z.ne_zero47) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (le_sInf fun z => (div_le_iff₀' hn).2 ?_)) (le_sInf fun z => ?_)
  ·
    have h1 := sInf_le_absExists_tensorProd_sub_defSum hℓ hG h6 ht (powerOf_ne_zero h0 (n + 1)) ((ExistsFinImpExistsImp.fn161 z).powerOf (n + 1))
    have h2 := aux333 hℓ hG h6 (powerOf_tensorProd_powerOf T z.fn161 (n + 1)).2
      (tensorProd_ne_zero (powerOf_ne_zero h0 _) (powerOf_ne_zero z.ne_zero47 _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (sInf_le_absExists_tensorProd hℓ hG h6 ht h0 z) hn.le
    have h2 := aux333 hℓ hG h6 (S := powerOf (n + 1) (tensorProd T z.fn161)) (T := tensorProd (powerOf (n + 1) T) (tensorProd z.fn161 (powerOf n z.fn161)))
      ((powerOf_tensorProd_powerOf T z.fn161 (n + 1)).1.trans ((ExistsImpEqGtDef.aux37 _).tensorProd
        (ExistsImpEqGtDef.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (powerOf_ne_zero (tensorProd_ne_zero h0 z.ne_zero47) _)
    have h3 := absExists_tensorProd_le_absExists_tensorProd hℓ hG h6 (powerOf_ne_zero h0 (n + 1)) z.ne_zero47 ((ExistsFinImpExistsImp.fn161 z).powerOf n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem sInf_sum_le_add {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfAbsExistsFinImpEq F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    sInfAbsExistsFinImpEq F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := absExists_tensorProd_sub_defSum hℓ hG h6 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := sInf_le_absExists_tensorProd hℓ hG h6 ht h0 w
  have h2 := absExists_sum_le_add (F := F) (ℓ := ℓ) (y := y) h6 (fun i => tensorProd (T i) w.fn161) (s := s + ε + F.val (defSumLogStruct w.fn161 y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [tensorProd, h]))).le)
    (tensorProd_sum_eq_sum_tensorProd T w.fn161 ▸ tensorProd_ne_zero h0 w.ne_zero47)
  rw [tensorProd_sum_eq_sum_tensorProd] at h1
  linarith

theorem sInf_le_sInf {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : LeSumEqGt A e S T) (h0 : S ≠ 0) :
    sInfAbsExistsFinImpEq F ℓ G S y ≤ sInfAbsExistsFinImpEq F ℓ G T y :=
  le_sInf fun z =>
    let ⟨_, hB⟩ := h.polynomial_leSum_tensorProd z.fn161
    (sInf_le_absExists_tensorProd hℓ hG h6 ht h0 z).trans
      (sub_le_sub_right (absExists_le_absExists hℓ hG h6 hB (tensorProd_ne_zero h0 z.ne_zero47)) _)

theorem sInf_tensorProd_allEq_eq {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    sInfAbsExistsFinImpEq F ℓ G (tensorProd T (allEq (A := M) U)) y =
      sInfAbsExistsFinImpEq F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : ExistsFinImpExistsImp (allEq (A := M) U) := .allEq U
  rw [← F.defSum_allEq_eq_gt]
  refine le_antisymm ((sInf_tensorProd_le_sInf hℓ hG h6 ht h0 hU.ne_zero14).trans
    (add_le_add le_rfl (sInf_le_defSum hℓ hG h6 ht hU.integral3 hU.ne_zero14))) (le_sInf fun z => ?_)
  have h1 := sInf_le_absExists_tensorProd_sub_defSum hℓ hG h6 ht h0 (hU.tensorProd (.fn161 z))
  have h2 := aux333 hℓ hG h6 (existsImp_tensorProd4 T (allEq (A := M) U) z.fn161).2
    (tensorProd_ne_zero h0 (tensorProd_ne_zero hU.ne_zero14 z.ne_zero47))
  rw [F.mul _ _ y hU.ne_zero14 z.ne_zero47] at h1
  linarith

def fn204 : ImpFintypeImp V where
  val T := sInfAbsExistsFinImpEq F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.zero_le8 _
  le8 U := ((eqGtG_nonneg F y).le8 U).trans hG
  mono := sInf_le_sInf2 hℓ hG h6 ht
  impFintypeImp := sInf_tensorProd_le_sInf hℓ hG h6 ht
  pow := sInf_powerOf_eq_mul hℓ hG h6 ht
  sum_le T _ := sInf_sum_le_add hℓ hG h6 ht T
  eq54 := sInf_le_sInf hℓ hG h6 ht
  unit := sInf_tensorProd_allEq_eq hℓ hG h6 ht
end cl

end CoreLib.Networks

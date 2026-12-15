import Arithmetic.ExplicitBounds.NSFactPrimeLt.FactPrime
import Arithmetic.ExplicitBounds.NSMulDefLe.RatToInt
import Arithmetic.CurveHeights.SmoothPlane
import Arithmetic.CurveHeights.LeImpOneDivLiftBound
import Arithmetic.ExplicitBounds.CurveHeights.PredMulTransferBoundMul
import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberMulAdd
import Arithmetic.ExplicitBounds.CurveHeights.Lemmas
import Arithmetic.ExplicitBounds.CurveHeights.Lemmas2
import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberEqGtAdd
import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberEqGtMul
import Arithmetic.ExplicitBounds.Curves.OneLeForm

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2 Arithmetic2.CurveHeights2
open _root_.NumberField Polynomial D E
open VarTEqGt (FieldNumberFieldFinrank24)

section
variable {F : Type} [Field F] [NumberField F]

theorem zero_le12 (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem zero_le_log_abs3 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem one_le_oneAdd4 (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F) : 1 ≤ Curves.oneAddSumMem G α β lam := by
  have h₁ : 0 ≤ sumMemSupport6 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le12 _
  have h₂ : 0 ≤ hP3 lam := Finset.sum_nonneg fun _ _ => zero_le12 _
  unfold Curves.oneAddSumMem
  linarith [zero_le12 α, zero_le12 β, zero_le_log_abs3 F]
end

theorem le_pow_mul_one {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h6 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L))
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h6).trans
        (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans
        (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) :=
        hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

open Assembly in
theorem ratCriterion_max_liftBound_addOne (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ)
    (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k)
    (hs : s ≤ k) : E.RatCriterion ι κ φ n s k (max (liftBound n (addOneMulAddMulMulAdd a s n k))
        (mulPowAddOne a s n k))
      (mulPowAddOne a s n k) :=
  NSFactPrimeLt.ratCriterion_add_one_mul_innerBound AuxPoly.factPrime100 ι κ φ hι hκ hφ ha hak
      hn hnk hs
    (le_max_left _ _) (le_max_right _ _) fun T eq45 h9 h10 wf hτ hc hE sp => by
      have h := leImp_one_div_liftBound T eq45 _ _ wf hτ hc hE sp
      rw [h9, h10] at h
      exact h

def liftBoundAddOneMul (a N d : ℕ) : ℕ :=
  Assembly.liftBound 2 (addOneMulAddMulMulAdd (10 * d) 1 2
      (NSMulDefLe.mulPowDef (mulAddCurveHeights2Section a N d)))
def mulTheorem (a N d : ℕ) : ℕ := mulPowAddOne (10 * d) 1 2
    (NSMulDefLe.mulPowDef (mulAddCurveHeights2Section a N d))

theorem field117 (a N d : ℕ) (hd : 1 ≤ d) : FieldCriterion d (Fin 5) (Fin 2) 2 1
    (Curves.mulAddOneMulDef a N d)
    (max (max (liftBoundAddOneMul a N d) (mulTheorem a N d))
        ((10 ^ 4 * mulAddCurveHeights2Section a N d ^ 8 * (mulTheorem a N d + 1)) ^ 2))
    ((mulTheorem a N d + 1 + 1) * mulAddCurveHeights2Section a N d) := by
  have h5 := le_mulAdd5 a N d
  have x3 := mul_le_mulAdd2 a N d
  have h9 : Curves.mulAddOneMulDef a N d ≤ mulAddCurveHeights2Section a N d :=
      le_trans (Nat.le_self_pow (by norm_num) _)
      (NSOneLeOne.powLe_mulAdd.1 _)
  have h10 : mulAddCurveHeights2Section a N d ≤ mulAddCurveHeights2Section a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h11 : 1000 * mulAddCurveHeights2Section a N d ≤ NSMulDefLe.mulPowDef (mulAddCurveHeights2Section a N d) := by
    unfold NSMulDefLe.mulPowDef; omega
  have hι : Fintype.card (NSMulDefLe.UnitFinAbbrev (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (NSMulDefLe.FinSectionVariable (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := ratCriterion_max_liftBound_addOne (NSMulDefLe.UnitFinAbbrev (Fin 5 × Fin d) Unit 1)
      (NSMulDefLe.FinSectionVariable (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (NSMulDefLe.mulPowDef (mulAddCurveHeights2Section a N d)) (by omega) (by omega)
        (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := NSMulDefLe.intCriterion_max_pow_mul (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1
      (mulAddCurveHeights2Section a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact NSOneLeOne.powLe_mulAdd.2 d (Fin 5) (Fin 2) 2 1
      (Curves.mulAddOneMulDef a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem fieldNumber_mulAdd_mul_add {a N d J₀ Q : ℕ} (hO :
    FieldCriterion d (Fin 5) (Fin 2) 2 1 (Curves.mulAddOneMulDef a N d) J₀ Q) :
    FieldNumberFieldFinrank24 a N d (mulAddDefMulAdd a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (one_le_oneAdd4 G α β lam)
  change AbcStatement2.ht t ≤ ((mulAddDefMulAdd a N d * (Q + 1) : ℕ) : ℝ) * Curves.oneAddSumMem G α β lam +
      (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have tendstoAtTop : (0 : ℝ) ≤ ((mulAddDefMulAdd a N d * (Q + 1) : ℕ) : ℝ) * Curves.oneAddSumMem G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have h9 : (J₀ : ℝ) ≤ AbcStatement2.ht t := by linarith
  have hc : ((mulAddDefMulAdd a N d * (Q + 1) : ℕ) : ℝ) * Curves.oneAddSumMem G α β lam < AbcStatement2.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, finBoolCubeAdd, m0, z, x3, M, x4, x5, x6, hz, hρ, hnx, hγ, x7, hMk, hp⟩ :=
    fieldNumber_mulAdd2 a N d J₀ Q F hd G α β lam hD s t hst hc h9
  obtain ⟨p, hpp, σ, x8, hkp, -, fn94⟩ := hO F hd J z (Curves.eval₂RenameZeroSubMul finBoolCubeAdd m0) (fun _ => 0)
      (fun _ => Curves.mulPowMulAdd a N + 1)
    (fun l => x3 * Curves.oneAbbrevFin a l) (fun _ => d * Curves.mulPowMulAdd a N * x3) M x4
        x5 hz hρ
    (fun j _ => ⟨le_trans (mulPow_add_one_le a N) (addMul_le_mulAdd a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) x6, hγ⟩)
    x7 hMk
  have hk : Curves.addMulPow a N < p := lt_of_le_of_lt (addMul_le_mulAdd a N d) hkp
  obtain ⟨abbrevDivNotEq, x9, h10⟩ := Curves.factPrime134 a N d
      (Curves.mulAddOneMulDef a N d) p σ finBoolCubeAdd m0 z x3 x6 (mul_addMul_le_mulAdd a N d) fun i => by
    obtain ⟨α', β', x10, x11, x12, x13, hxz, hx, hm, x14⟩ := hp p (σ i) x8 hkp
    exact Curves.factPrime148 a N p hk (finBoolCubeAdd.map (MvPolynomial.map (σ i))) (σ i m0)
        (fun l => σ i (z l)) α' β' x10 x11 x12 x13 hxz
      hx hm x14
  exact h10 (fn94 abbrevDivNotEq x9)

theorem pred_mul_liftBound_addOne {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : Pred2 X 288 (2 * k + 2)) :
    Pred2 X (3100000000000000 * d) (Assembly.liftBound 2 (addOneMulAddMulMulAdd (10 * d) 1 2 k)) ∧
      Pred2 X (154000000 * d) (mulPowAddOne (10 * d) 1 2 k) := by
  have h9 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : Pred2 X (527040 * d) (AbcSetup.innerBound
      (10 * d) 1 2 k) :=
      (hk.pow _).mono h2 (by omega)
  have hE : Pred2 X 4608 (Assembly.mulAddPow2 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := pred_mul_transferBound_mul hd hX hE
  have ho : E.Lifting.liftExp 2 * 530 = 1198860 := by
    unfold E.Lifting.liftExp maxDefMulPow
    norm_num
  unfold mulPowAddOne addOneMulAddMulMulAdd addOneMul4 mulPowDefEqAdd Assembly.liftBound
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize AbcSetup.innerBound (10 * d) 1 2 k = R at hR ⊢
  generalize Assembly.transferBound (50 * d) 2 (Assembly.mulAddPow2 1 k) = D at hD ⊢
  have hm := (Pred2.const (a := 100) h9 2 (by norm_num)).mul (((hR.aux42 h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((Pred2.const (a := 3) h9 1 (by norm_num)).pow _)).pow _).mono h2
      (by omega),
    (((hm.pow 12).aux42 h2).mul hR).mono h2 (by omega)⟩

theorem fn123 : FieldNumberMulPowMulPow := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := sizeBound2 a N d ha hN h8
  have hc := oneLe11 a N d ha hN h8
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨tendstoAtTop, hQ⟩ : Pred2 _ _ (liftBoundAddOneMul a N d) ∧ Pred2 _ _ (mulTheorem a N d) :=
      pred_mul_liftBound_addOne h8 hX ⟨hk⟩
  have h := fieldNumber_mulAdd_mul_add (field117 a N d h8) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX tendstoAtTop hQ ⊢
  generalize liftBoundAddOneMul a N d = J at tendstoAtTop h
  generalize mulTheorem a N d = Q at hQ h
  generalize mulAddCurveHeights2Section a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : Pred2 X 36 K := ⟨hK⟩
  have hS := (((Pred2.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul
      (hQ.aux42 h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (one_le_oneAdd4 G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((Pred2.mk hc).mul ((((hQ.aux42 h2).aux42 h2).mul hK').aux42 h2)).mono h2 (by omega)).le
  · exact max_le (max_le (tendstoAtTop.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le)
        (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h6 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f')
    (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤
        X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := le_pow_mul_one (T := T - B) (h := h - X ^ k * B) hX hH hL h6 hY he hS (by linarith)
      (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem superelliptic : Superelliptic := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf x3 s t hst
  obtain ⟨G, α, β, lam, hD, hS, x2⟩ := fieldNumber_eq_gt_add N m a F hN ha hm f hf x3
  have hT := fn123 a N d F hd G α β lam hD s t (x2 s t hst)
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h8
  have h9 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ hU2 f := Finset.sum_nonneg fun _ _ => zero_le12 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (zero_le_log_abs3 F) (by positivity)
      (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [zero_le12 t])
      (one_le_pow₀ (by linarith)))

theorem smoothPlane : SmoothPlane := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, x2⟩ := fieldNumber_eq_gt_mul N F hN G hG
  have hT := fn123 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have h8 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ hP3 G := Finset.sum_nonneg fun _ _ => zero_le12 _
  have hL := zero_le_log_abs3 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h9 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast h8)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT h9 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h10 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases x2 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith)
        (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans
          (mul_le_mul_of_nonneg_right hc (by linarith [zero_le12 t])))

end ExplicitBounds2.CurveHeights2

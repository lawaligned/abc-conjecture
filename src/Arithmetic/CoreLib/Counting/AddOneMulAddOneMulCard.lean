module

public import Arithmetic.CoreLib.Counting.NrmLePow
public import Arithmetic.CoreLib.Counting.FinAbbrevEq

@[expose] public section

namespace CoreLib.Counting.NSBoolCubeAdd
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : Struct67}

lemma card_boolCube_eq_pow_card_finAdd_mul : card 𝓛.boolCubeImpFinAdd = 2 ^ (card 𝓛.finAddOneFinAbbrev * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_boolCube_eq_pow_add_card_finAbbrev : card 𝓛.boolCubeImpFinBoolCubeAdd = 2 ^ ((𝓛.k₀ + card 𝓛.finAbbrevEqFinBool * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma nrm_prodEq_le_pow {D h8 : ℕ} {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} (hE : ∀ z, nrm D (E z) ≤ 2 ^ h8) (x : BoolCube 𝓛.T → 𝓛.Pred36 → F) :
    nrm D (𝓛.fn237 (prodEqGtStructureImpSrc E) x) ≤ 2 ^ (card 𝓛.fn293 * (card 𝓛.fn290 * 2 ^ (𝓛.l + 1) + h8) * 2 ^ 𝓛.T) := by
  have hc : card (BoolCube 𝓛.T → (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.fn293 * card 𝓛.fn290 * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine nrm_le_pow (nrm_sum_le_pow hc fun sl => nrm_mul_le_pow_add (a := 0) (nrm_le_pow2 (ExistsSignTypeEq.indic _))
    (nrm_mul_le_pow_add (a := 0) (nrm_le_pow2 (ExistsSignTypeEq.indic _))
      (nrm_prod_le_pow fun g => nrm_prod_le_pow fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma supportedBetween_zero_prodEq {i : ℕ} {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing} (hE : ∀ z, SupportedBetween 0 i (E z)) (x : BoolCube 𝓛.T → 𝓛.Pred36 → F) :
    SupportedBetween 0 i (𝓛.fn237 (prodEqGtStructureImpSrc E) x) :=
  SupportedBetween.aux16 fun _ _ => (ExistsSignTypeEq.indic _).f670928.mul ((ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun _ _ => SupportedBetween.aux5 fun _ _ => hE _))

abbrev OppositePair (𝓛 : Struct67) :=
  Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 → F) → (BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F) → (BoolCube 𝓛.T → 𝓛.finBoolCubeAbbrev → F) → GroupRing

variable {x : ℕ} (P : GoodBoolCubeImp 𝓛 x) (w : BoolCube 𝓛.T × Fin 𝓛.field65 → Term (𝓛.l + 1)) (h : ℕ)

def mulIndicGood (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (x s : 𝓛.boolCubeImpFinAdd) : GroupRing := fn7 h * (indic (P.good fun g k => γ g (.inl k)) *
  ((P.impImp fun g k => γ g (.inl k)).indicInrInl γ w * (P.impImp fun g k => γ g (.inl k)).indicEqOne 0 γ x s))
def eqGtInlIndicEqOne (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (x s : 𝓛.boolCubeImpFinAdd) : GroupRing := (P.impImp fun g k => γ g (.inl k)).indicEqOne 1 γ x s

lemma mul_linForm_finBool_eq (finBoolFin : OppositePair 𝓛) (xl h6 : 𝓛.boolCubeImpFinAdd) : fn7 h * P.linForm w finBoolFin xl h6 =
    fn215 𝓛.eqGtOneEqGt (mulIndicGood P w h) (eqGtInlIndicEqOne P) (fun c z => finBoolFin c ((P.impImp fun g k => z.1 g (.inl k)).fn197 c z)) xl h6 :=
  mul_finBool_eq_gt ..

lemma existsSign_eqGt (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (x s : 𝓛.boolCubeImpFinAdd) : ExistsSignTypeEq (eqGtInlIndicEqOne P γ x s) := ExistsSignTypeEq.indic _

lemma supportedBetween_zero_mulIndic {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (x s : 𝓛.boolCubeImpFinAdd) : SupportedBetween 0 i (mulIndicGood P w h γ x s) :=
  ((supportedBetween_zero_one h).mono le_rfl hi).mul ((ExistsSignTypeEq.indic _).mul ((ExistsSignTypeEq.indic _).mul (ExistsSignTypeEq.indic _))).f670928

lemma nrm_mulIndic_le_pow {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (x s : 𝓛.boolCubeImpFinAdd) :
    nrm D (mulIndicGood P w h γ x s) ≤ 2 ^ m :=
  nrm_mul_le_pow (nrm_le_pow (nrm_le_pow_div hD h) hm) ((ExistsSignTypeEq.indic _).mul ((ExistsSignTypeEq.indic _).mul (ExistsSignTypeEq.indic _)))

variable {Struct60 : Frame} {i k c m g r : ℕ} {finBoolFin o1 : OppositePair 𝓛}

lemma add_one_mul_add_one_mul_card (H : ∀ j, FintypeImpGroupRing Struct60 h (i + j.1 * k) k c (finBoolFin j) (o1 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, SupportedBetween 0 i (finBoolFin j z a b)) (e' : ∀ j z a b, SupportedBetween 0 (i + j.1 * k + k) (o1 j z a b))
    (n : ∀ j z a b, nrm Struct60.D (finBoolFin j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, nrm Struct60.D (o1 j z a b) ≤ 2 ^ m)
    (hm : h / Struct60.D + 1 ≤ m) (hΓ : card 𝓛.boolCubeImpFinBoolCubeAdd ≤ 2 ^ g) (hS : card 𝓛.boolCubeImpFinAdd ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    Eq7 Struct60.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (Struct60.ρ h r * card 𝓛.boolCubeImpFinBoolCubeAdd * card 𝓛.boolCubeImpFinAdd / 2 ^ Struct60.Δ))
      (fun xl h6 => aux25 Struct60.H i (fn7 h * P.linForm w finBoolFin xl h6))
      fun xl h6 => aux25 Struct60.H (i + (𝓛.H + 1) * k) (fn7 h * P.linForm w o1 xl h6) := by
  simp only [mul_linForm_finBool_eq]
  obtain ⟨field97, d1, d2⟩ := mul_add_mul_card 𝓛.eqGtOneEqGt (mulIndicGood P w h) (eqGtInlIndicEqOne P) _ _
    (fun j => fintypeImp_struct_eq_gt (H j) fun z : 𝓛.boolCubeImpFinBoolCubeAdd × 𝓛.boolCubeImpFin × 𝓛.boolCubeImpFin => (P.impImp fun g k => z.1 g (.inl k)).fn197 j z)
    (supportedBetween_zero_mulIndic P w h hi) (fun _ _ _ => (existsSign_eqGt ..).f670928) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (nrm_mulIndic_le_pow P w h Struct60.zeroLt10 hm)
    (fun _ _ _ => nrm_le_pow2 (existsSign_eqGt ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨field97, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact le188 Struct60 h hr

lemma existsAbs_one_div_pow_aux_mul_linForm (hi : 1 ≤ i) (e : ∀ j z a b, SupportedBetween 0 i (finBoolFin j z a b)) (n : ∀ j z a b, nrm Struct60.D (finBoolFin j z a b) ≤ 2 ^ m)
    (hm : h / Struct60.D + 1 ≤ m) (hΓ : card 𝓛.boolCubeImpFinBoolCubeAdd ≤ 2 ^ g) (hS : card 𝓛.boolCubeImpFinAdd ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + Struct60.s ≤ Struct60.H i) (xl h6 : 𝓛.boolCubeImpFinAdd) :
    ExistsAbsSub (1 / 2 ^ Struct60.s) (aux25 Struct60.H i (fn7 h * P.linForm w finBoolFin xl h6))
      (aux25 Struct60.H (i + 1) (fn7 h * P.linForm w finBoolFin xl h6)) := by
  rw [mul_linForm_finBool_eq]
  exact trunc ((supportedBetween_zero_finBool _ (supportedBetween_zero_mulIndic P w h hi) (fun _ _ _ => (existsSign_eqGt ..).f670928) (fun _ _ _ _ => e _ _ _ _)
    xl h6).mono le_rfl i.le_succ) (nrm_finBool_le_pow _ (nrm_mulIndic_le_pow P w h Struct60.zeroLt10 hm)
    (fun _ _ _ => nrm_le_pow2 (existsSign_eqGt ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl h6) hc

end
end CoreLib.Counting.NSBoolCubeAdd

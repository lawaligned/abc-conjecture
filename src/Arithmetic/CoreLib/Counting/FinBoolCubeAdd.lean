module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma ExistsFintypeBoolCube.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (BoolCube T → ι ⊕ κ → F) → GroupRing}
    {Ψ : I → (BoolCube T → ι → F) → GroupRing} (h : ExistsFintypeBoolCube s α Φ) (G : I → (BoolCube T → ι → F) → BoolCube T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = indic (b = G i x) * Ψ i x) : ExistsFintypeBoolCube (card κ + s) α Ψ :=
  h.aux16.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_indic_eq_mul_eq2 (G i x) fun _ => Ψ i x

namespace ExistsAtTopDiv
variable (𝓛 : Struct67)

abbrev fn299 := (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) × BoolCube (𝓛.l + 1)
abbrev finBoolCubeAdd := Fin 𝓛.k₀ ⊕ 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1)
abbrev finAddOneAddOne := Fin (𝓛.H + 1 + 1) × 𝓛.finAddOneFinAbbrev × BoolCube 𝓛.l
abbrev field46 := Fin (𝓛.H + 1) × 𝓛.boolFinAbbrevAbbrev ⊕ 𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ Fin 𝓛.field99
abbrev finBoolVariableDef := (fn299 𝓛 ⊕ finBoolCubeAdd 𝓛 ⊕ finAddOneAddOne 𝓛) ⊕ field46 𝓛

variable {𝓛}

def fn190 (p : ImpSrcImp 𝓛) (g : BoolCube 𝓛.T) : field46 𝓛 → F :=
  Sum.elim (fun k => p.eqGt22 k.1 g k.2) (Sum.elim (fun k => p.fn68 (g, k.1) k.2)
    fun r => indic (p.existsSrcOne (g, .inr (.inl (r, false))) ≠ none))
def inlOneCons (s : F) (w : BoolCube 𝓛.T → fn299 𝓛 → F) : 𝓛.boolCubeImpFinAdd := fun g k => w g (.inl k.1, Fin.cons s k.2)
def oneInrDef (w : BoolCube 𝓛.T → fn299 𝓛 → F) (a : BoolCube 𝓛.T × Fin 𝓛.field65) : Term (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def defImpSrcBoolCube (u : BoolCube 𝓛.T → finAddOneAddOne 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.boolCubeImpFinAdd := fun g k => u g (e, k)
def fn193 (p : ImpSrcImp 𝓛) (w : BoolCube 𝓛.T → fn299 𝓛 → F) (γ : 𝓛.boolCubeImpFinBoolCubeAdd) (u : BoolCube 𝓛.T → finAddOneAddOne 𝓛 → F) (g : BoolCube 𝓛.T) : finBoolVariableDef 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (fn190 p g)

lemma encode_eq_existsSrc_one_inl (p : ImpSrcImp 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) :
    encode (p.fn68 o) = (p.existsSrcOne (o.1, .inl o.2)).elim 0 Fin.val ∧ encode (p.fn68 o) < 𝓛.H + 1 := by
  have h : (p.existsSrcOne (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.existsSrcOne (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : encode (p.fn68 o) = _ := encode_invFun_eq_prj (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma abs_encode_eq_le_add {p : ImpSrcImp 𝓛} (hp : p.IsValid) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev | encode (p.fn68 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (encode_eq_existsSrc_one_inl p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def elimEqGt17 (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ (𝓛.finAddOneFinAbbrev ⊕ 𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) × BoolCube 𝓛.l → finBoolVariableDef 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma aux499 [V : Val] {c : ℕ} (hn : 𝓛.FintypeExistsBoolCube c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BoolCube 𝓛.T → finBoolVariableDef 𝓛 → F) → GroupRing, field30 (c * card 𝓛.finAddOneFinAbbrev * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : ImpSrcImp 𝓛, p.IsValid → ∀ w γ u, Θ (fn193 p w γ u) = p.indicEqOne s γ (inlOneCons s w) (defImpSrcBoolCube u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (BoolCube 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (elimEqGt17 s e i), ?_, fun p hp w γ u => ?_⟩
  · refine fn186.mono (fn186.comp (f := fun x i => x (elimEqGt17 s e i)) (field30.lift h1) fun _ => .aux45 _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev,
        (fun t => fn193 p w γ u o.1 (elimEqGt17 s e (.inl (o.2, t)))) = p.fn68 o := fun _ => rfl
    refine (h2 (fun g i => fn193 p w γ u g (elimEqGt17 s e i)) (by simpa only [hk] using abs_encode_eq_le_add hp hb)
      fun o => by simpa only [hk] using (encode_eq_existsSrc_one_inl p hb o).2).trans (indic_eq_indic ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma groupRing_field_pow_add [V : Val] : ∃ Θ : (BoolCube 𝓛.T → finBoolVariableDef 𝓛 → F) → GroupRing, field30 (2 ^ (𝓛.l + 1) * (𝓛.field99 + 𝓛.field65)) Θ ∧
    ∀ (p : ImpSrcImp 𝓛) w γ u, Θ (fn193 p w γ u) = p.indicInrInl γ (oneInrDef w) := by
  have field5 : ∀ k : 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1), Unary fun x : finBoolVariableDef 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .aux45 _
  have h := card_mul_eq_gt fun j : BoolCube (𝓛.l + 1) => add_eq_gt_indic
    (card_mul_eq_gt fun r : Fin 𝓛.field99 => one_eq_gt_indic (Unary.aux45 (.inr (.inr (.inr r)))) (field5 (.inr (.inl r), j))
      (field5 (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (card_mul_eq_gt fun a : Fin 𝓛.field65 => one_eq_gt_indic (field5 (.inr (.inr a), j)) (Unary.aux45 (.inl (.inl (.inr a, j))))
      (field5 (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, fn186.mono (fn186.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_indic_eq_indic]
  refine indic_eq_indic (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [fn193, fn190, indic_eq_one_iff]

def elimEqGtInrInl (c : Fin (𝓛.H + 1)) : 𝓛.Pred36 ⊕ Bool × 𝓛.finBoolCubeAbbrev → finBoolVariableDef 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma eq_gt_elimEq_eq_eqGt_defImp_castSucc (p : ImpSrcImp 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => fn193 p w γ u g (elimEqGtInrInl c i)) =
    fn251 (p.fn197 c (γ, (𝓛.eqGtOneEqGt c (defImpSrcBoolCube u c.castSucc)).1, (𝓛.eqGtOneEqGt c (defImpSrcBoolCube u c.succ)).1))
      (𝓛.eqGtOneEqGt c (defImpSrcBoolCube u c.castSucc)).2 (𝓛.eqGtOneEqGt c (defImpSrcBoolCube u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end ExistsAtTopDiv

end
end CoreLib.Counting

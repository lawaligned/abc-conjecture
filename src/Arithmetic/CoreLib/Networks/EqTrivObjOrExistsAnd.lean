module

public import Arithmetic.CoreLib.Networks.PredInf
public import Arithmetic.CoreLib.Networks.FintypeImpTag
public import Arithmetic.CoreLib.Networks.TameAnd

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace CoreLib.Networks.NSAux4
open LatticeSystem.Sub

variable {r₀ : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} {I : Finset BitIdx} (F : VarPathBitIdxImp r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def EqTrivObjOr2 (u : F.C) : Prop := u = F.pc VarPath.trivObj ∨ ∃ x b, field45 I x ∧ 0 < field41 I x ∧ u = F.field146 x b
def EqTrivObjOrExistsAnd (τ : F.R) : Prop := τ = F.pr VarPath.trivObj ∨ ∃ x b, field45 I x ∧ 0 < field41 I x ∧ τ = F.sτ x b

theorem aux260 (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (fn162 0 fun _ => F.pr VarPath.trivObj) (fn162 0 fun _ => F.pc VarPath.trivObj) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.aux52 (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.aux2 _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem aux52 [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, EqTrivObjOr2 F (a i)) (v : Matrix μ ι ℚ) :
    ZeroLeImpZeroEq F.r (F.pc VarPath.trivObj) (F.pr VarPath.trivObj) a v := fun c hc => F.aux52 a v c hc ha

theorem field59 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, EqTrivObjOrExistsAnd F (b k)) (v : Matrix κ μ ℚ) :
    ZeroLeImp F.r (F.pc VarPath.trivObj) (F.pr VarPath.trivObj) b v := fun c hc => F.field59 b v c hc hb

structure FintypeImpTag {C R : Type} (r : FintypeImpTagNamespace C R) (f3 : F.C → C) (fr : F.R → R) : Prop where
  struct : r.Struct55
  fintypeImpTag2 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map f3 ∘ a) m = F.r.N b a m
  fintypeImpTrivObj : ∀ u, EqTrivObjOr2 F u → r.FintypeImpTag3 (f3 u) (f3 (F.pc VarPath.trivObj))
  fintypeImp5 : ∀ τ, EqTrivObjOrExistsAnd F τ → r.FintypeImpTag4 (fr τ) (fr (F.pr VarPath.trivObj))

variable {F} {C R : Type} {r : FintypeImpTagNamespace C R} {f3 : F.C → C} {fr : F.R → R} {ρ : ZeroImpSubUnitImp r}

def EqBotOr (f3 : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : zero2 ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, EqTrivObjOr2 F u ∧ EqTrivObjOrExistsAnd F τ ∧ U = aux23 W (f3 u) ∧ U = botEq W (fr τ)

theorem gaussianReal_zero_eq_zero_gaussianReal_zero (b : ℝ) : gaussianRealZeroOne2 0 b = 0 ∨ gaussianRealZeroOne2 0 b = 1 := by
  unfold gaussianRealZeroOne2
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace FintypeImpTag
variable (E : FintypeImpTag F r f3 fr) (W : zero2 ρ (f3 (F.pc VarPath.trivObj)) (fr (F.pr VarPath.trivObj)))
include E

theorem oneOne_eq2 (b : Tag F.R) (a : Tag F.C) : r.one_one (b.map fr) (a.map f3) = F.r.one_one b a :=
  congrArg NNReal.toReal (E.fintypeImpTag2 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem dimOf_eq_gt_aux_eq_zero_eq {a : ι → F.C} (ha : ∀ i, EqTrivObjOr2 F (a i)) (q : Matrix μ ι ℚ) :
    FinSystem.dimOf (M := W.N) (fn86 q fun i => aux23 W (f3 (a i))) = F.r.N (fn162 0 fun _ => F.pr VarPath.trivObj) (fn162 0 a) q := by
  rw [NSAux4.dimOf_eq_gt_aux_eq_zero_eq (fun i => E.fintypeImpTrivObj _ (ha i)), ← E.fintypeImpTag2]
  rfl

theorem dimOf_eq_eqGt_eq_gt_botEq_eq [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, EqTrivObjOrExistsAnd F (b k)) (p : Matrix κ μ ℚ) :
    FinSystem.dimOf (M := W.N) (eqGt15 p fun k => botEq W (fr (b k))) =
      Fintype.card μ - F.r.N (fn162 0 b) (fn162 0 fun _ => F.pc VarPath.trivObj) p := by
  rw [NSAux4.dimOf_eq_eqGt_eq_gt_botEq_eq (fun k => E.fintypeImp5 _ (hb k)), ← aux260 F μ, ← E.fintypeImpTag2, ← E.fintypeImpTag2]
  rfl

theorem dimOf_top_sub_eq : FinSystem.dimOf (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.dimOf_eq_eqGt_eq_gt_botEq_eq W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [eqGt_eq_top2, F.r.zero] using h

theorem aux47 (h : MoveFintypeImp r₀) {x : VarPath BitIdx} (hx : field45 I x) :
    field4 r (fun (_ : Bool) y => f3 (F.pc (aux48 x y))) (fun _ y => fr (F.pr (aux48 x y)))
      fun _ _ => VarPath.innerOn I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.tameAnd4
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.aux48 _) fun _ => hx.aux48 _, ← E.fintypeImpTag2]
  rfl

theorem eqBot_read_unit_zero (h : MoveFintypeImp r₀) {x : VarPath BitIdx} (hx : field45 I x) (b : ℝ) :
    EqBotOr f3 fr W (W.read Unit (ρ.zero3 ⟨fr (F.pr VarPath.trivObj), 0⟩ (fun y => f3 (F.pc (aux48 x y))) 0 b)) := by
  have h0 : aux48 x 0 = VarPath.trivObj := ite_eq_left le_rfl
  have hF := E.aux47 h hx
  have hc : ∀ _ : Bool, f3 (F.pc (aux48 x 0)) = f3 (F.pc VarPath.trivObj) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (aux48 x 0)) = fr (F.pr VarPath.trivObj) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (VarPath.innerOn I x x)).eq_or_lt with hσ | hσ
  · have hb := le_zero_and_zero ρ ⟨fr (F.pr VarPath.trivObj), 0⟩ (fun y => f3 (F.pc (aux48 x y))) 0 b
    rw [h0] at hb
    have hl := dimOf_read_eq_rel W le_sup_right ((pow_unit_eq2 _).le.trans hb.1) (hb.2.trans (pow_unit_eq2 _).ge)
    rw [pow_unit_eq2, hF.rel_zero_eq_ofReal_exp_mul_gaussianReal hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases gaussianReal_zero_eq_zero_gaussianReal_zero b with e | e <;> rw [e] at hl
    · exact .inl (FinSystem.eq282 bot_le (by simp [hl, FinSystem.dimOf_bot_sub_eq])).symm
    · exact .inr (.inl (FinSystem.eq282 le_top (by simp [hl, E.dimOf_top_sub_eq W])))
  · have hu : EqTrivObjOr2 F (F.field146 x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : EqTrivObjOrExistsAnd F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.zero_eq_zero9 hc hr ρ E.struct true (Real.sqrt_pos.1 hσ)
        ⟨E.fintypeImpTrivObj _ hu, fun y hy => (E.oneOne_eq2 ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.oneOne_eq2 ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.zero_eq_zero8 hc hr ρ E.struct true (Real.sqrt_pos.1 hσ)
        ⟨E.fintypeImp5 _ hτ, fun y hy => (E.oneOne_eq2 ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.oneOne_eq2 ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end FintypeImpTag

variable {W : zero2 ρ (f3 (F.pc VarPath.trivObj)) (fr (F.pr VarPath.trivObj))}

theorem eqTriv_and_eq_gt {U : ι → W.N.Sub Unit} (hU : ∀ i, EqBotOr f3 fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, EqTrivObjOr2 F (a i)) ∧ fn86 q U = fn86 q' fun i => aux23 W (f3 (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), EqTrivObjOr2 F u ∧ along (fun m => q m i) (U i) = along v (aux23 W (f3 u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (LatticeSystem.Sub.bot_sub_map_eq _).trans (le_bot_iff.1 (map_le_iff_le.2 (le_top.trans (pullback_zero_matrix_eq _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, aux_eq_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha fn94 using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => fn94 i⟩

theorem eqTriv_and_eqGt_eq_eqGt_eq_gt {K : κ → W.N.Sub Unit} (hK : ∀ k, EqBotOr f3 fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, EqTrivObjOrExistsAnd F (b k)) ∧ eqGt15 p K = eqGt15 p' fun k => botEq W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), EqTrivObjOrExistsAnd F τ ∧
      (K k).pullback (fun _ m => p k m) = (botEq W (fr τ)).pullback fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, botEq_eq_bot2]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (top_sub_pullback_eq_top _).trans (pullback_zero_matrix_eq _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb fn94 using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => fn94 k⟩

end CoreLib.Networks.NSAux4

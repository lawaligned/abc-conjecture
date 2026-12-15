module

public import Arithmetic.CoreLib.JetTheory.LeSupportedTheoremUniv
public import Arithmetic.CoreLib.JetTheory.ExistsAtEqGtBasisVecInvMulBasisVec

@[expose] public section

open Filter Finsupp
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ}

def mapMulAdd (G : Struct50 p m) : Struct50 p m :=
  G.map (eq_gt_eq_gt2 p m (2 * · + 1) - eq_gt_eq_gt2 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • eq_gt_eq_gt2 p m (2 * ·))

theorem mapMul_bot_struct_eq : mapMulAdd (⊥ : Struct50 p m) = ⊥ := by simp [mapMulAdd]

theorem mapMul_eq_mapMul (G G' : Struct50 p m) : mapMulAdd (G ⊔ G') = mapMulAdd G ⊔ mapMulAdd G' := by
  simp only [mapMulAdd, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def fn234 (y : VecPow p m) : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m :=
  (Finsupp.lapply 0).smulRight (eq_gt_eq_gt2 p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (eq_gt_eq_gt2 p m (2 * ·) y)

theorem eq_zero_smul_eqGt (y v : VecPow p m) : fn234 y v = v 0 • eq_gt_eq_gt2 p m (2 * · + 1) y + v 1 • eq_gt_eq_gt2 p m (2 * ·) y := rfl

theorem field_zero_one_sub (y : VecPow p m) : (field27 0 0 1 (-1)).map (fn234 y) = mapMulAdd (fn287 y) := by
  simp only [field27, mapMulAdd, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [eq_zero_smul_eqGt, sub_eq_add_neg]
  · simp [eq_zero_smul_eqGt, Nat.cast_smul_eq_nsmul]

theorem single_zero_one_eq (y : VecPow p m) : Eq6 (fn234 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [eq_zero_smul_eqGt] using
      map_eqGt_le_supportedTheorem (le_supportedTheorem_univ ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [eq_zero_smul_eqGt] using
      map_eqGt_le_supportedTheorem (le_supportedTheorem_univ ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [eq_zero_smul_eqGt]

variable [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} {X : ActSysActionStruct m Ω κ}

namespace ActSysActionStruct.AbsAbs

theorem absAbs_eq_gt_mod {G : Struct50 p m} (hG : G.FG) : X.AbsAbs (fun l => (l % 2 : ℕ)) (mapMulAdd G) := by
  have base : X.AbsAbs (Finsupp.single (0 : ℕ) (1 : ℤ)) (field27 0 0 1 (-1)) :=
    absAbs2 ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.existsAt_single_one_field2 (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [mapMul_bot_struct_eq] using bot_bot
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, mapMul_eq_mapMul]
    exact (field_zero_one_sub y ▸ base.map (single_zero_one_eq y)).aux20 ih

theorem absAbs_eq_gt_div {w : ℕ → ℤ} {G : Struct50 p m} (h : X.AbsAbs w G) : X.AbsAbs (fun l => w (l / 2)) (mapMulAdd G) := by
  have g₀ : Eq6 (eq_gt_eq_gt2 p m (2 * ·)) w fun l => w (l / 2) := eqGt36 fun l => congrArg w (by omega)
  have g₁ : Eq6 (eq_gt_eq_gt2 p m (2 * · + 1)) w fun l => w (l / 2) := eqGt36 fun l => congrArg w (by omega)
  exact (h.map (g₁.aux36 g₀)).aux20 (h.map (g₀.smul _))

theorem aux29 {G : Struct50 p m} (h : X.AbsAbs Nat.cast G) :
    X.AbsAbs Nat.cast (G.map (eq_gt_eq_gt2 p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.absAbs_eq_gt_div.add (absAbs_eq_gt_mod h.1)).map (w' := Nat.cast)
    (eqGt36 (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : eq_gt_eq_gt2 p m (fun l => l / 2 + l % 2) ∘ₗ eq_gt_eq_gt2 p m (2 * ·) = LinearMap.id := eqGt_comp_eqGt_eq fun l => by omega
  have e₁ : eq_gt_eq_gt2 p m (fun l => l / 2 + l % 2) ∘ₗ eq_gt_eq_gt2 p m (2 * · + 1) = eq_gt_eq_gt2 p m (· + 1) := by
    rw [eqGt_comp_eqGt_eq_eqGt_comp]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [mapMulAdd, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end ActSysActionStruct.AbsAbs
end CoreLib.JetTheory

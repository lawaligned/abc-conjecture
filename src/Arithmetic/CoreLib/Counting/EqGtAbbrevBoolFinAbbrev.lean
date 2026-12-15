module

public import Arithmetic.CoreLib.Counting.ElimEqInlEqSrc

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

def Struct67.fn212 (𝓛 : Struct67) (w : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) → Term (𝓛.l + 1))
    (y : BoolCube 𝓛.T × Fin 𝓛.field99 → Term (𝓛.l + 1)) (n : 𝓛.bool) : Term (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma cond_decide_eq_one (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace ImpSrcImp
variable {𝓛 : Struct67} (p : ImpSrcImp 𝓛) (w : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field65) → Term (𝓛.l + 1))
  (y : BoolCube 𝓛.T × Fin 𝓛.field99 → Term (𝓛.l + 1))

def oneEqGtOneEq (j : BoolCube (𝓛.l + 1)) : BoolCube 𝓛.T × (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field70) → F :=
  one3 (fun _ => 1) (𝓛.ψ p.fn68) fun o => w (o.1, .inl o.2) j
def fn185 (s : F) : 𝓛.boolCubeImpFinAdd := fun g k => p.oneEqGtOneEq w (Fin.cons s k.2) (g, .inl k.1)
def field5 (g : BoolCube 𝓛.T) (k : 𝓛.finAbbrevEqFinBool × BoolCube (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.oneEqGtOneEq w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def window (j : 𝓛.boolCubeFinAdd) : 𝓛.boolCubeAddOneDefEqGt → F := Sum.elim (p.boolCubeImpField j) fun s => (p.src j s.1).elim 0 (𝓛.fn212 w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.boolCubeImpFinBoolCubeAdd}

lemma oneEq_eq_one_inl (hψ : p.Struct33) (j : BoolCube (𝓛.l + 1)) (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) :
    p.oneEqGtOneEq w j (𝓛.ψ p.fn68 o) = w (o.1, .inl o.2) j := one_eq_one_eq hψ.inj _ o

lemma elimEq_eqGt_zero_one (hψ : p.Struct33) (hγ : ∀ g k, γ g (.inr k) = p.field5 w y g k)
    (sl : (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F) {g : BoolCube 𝓛.T} {i : 𝓛.abbrev2} {n : 𝓛.bool}
    (hi : p.elimEqGt14 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.elimEqGt5 (p.fn197 c (γ, (𝓛.eqGtOneEqGt c (p.fn185 w 0)).1, (𝓛.eqGtOneEqGt c (p.fn185 w 1)).1) g) sl i = 𝓛.fn212 w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (elimEq_inr_inl_eq hψ).1 hi
    have h := cond_decide_eq_one (j 0) fun s => p.oneEqGtOneEq w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ oneEq_eq_one_inl hψ j o))
    simp only [Struct67.elimEqGt5, fn197, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (elimEq_inr_inl_eq_some_iff_exists hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [field5, Sum.elim_inl, ← ho]
    exact oneEq_eq_one_inl hψ j o
  · obtain ⟨-, rfl⟩ := elimEq_inr_eq_some.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma eqGt_abbrev_bool_finAbbrev (hp : p.IsValid) (hψ : p.Struct33) (hγ : ∀ g k, γ g (.inr k) = p.field5 w y g k)
    (sl : BoolCube 𝓛.T → (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F) {x : BoolCube 𝓛.T → 𝓛.Pred36 → F}
    (hx : x = p.fn197 c (γ, (𝓛.eqGtOneEqGt c (p.fn185 w 0)).1, (𝓛.eqGtOneEqGt c (p.fn185 w 1)).1)) :
    eqGtEqBoolCube (fun g (k : 𝓛.abbrev2 × ((Bool ⊕ 𝓛.finAbbrevEq) ⊕ BoolCube (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.elimEqGt5 (x g) (sl g) k.1)) =
    indic (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.fn212 w y n) := by
  subst hx
  rw [eqGtEqBoolCube, @eq218 Val.fn283]
  refine indic_eq_indic ((eq_of_impExists_oneLt3 (fun i : BoolCube 𝓛.T × 𝓛.abbrev2 => p.elimEqGt14 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.eqEq10
    𝓛.injective15 (𝓛.fn212 w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => eq568 hp hψ i k) (fun i n => elimEq_one_eq_some_and_isLeft_iff hp hψ i)
    fun i n hi li => elimEq_eqGt_zero_one hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.elimEqGt14 c i.1 i.2 = none <;> simp [fn197, eqGt22, h]
  · simp [fn197, eqGt22, hi]
  · funext k; simp [fn197, eqGt22, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma eqGt_zero_one_eqGt (hp : p.IsValid) (hψ : p.Struct33) (hγ : ∀ g k, γ g (.inr k) = p.field5 w y g k)
    (Φ : (BoolCube 𝓛.T → 𝓛.fn293 × 𝓛.boolCubeAddOneDefEqGt → F) → GroupRing) :
    𝓛.fn237 Φ (p.fn197 c (γ, (𝓛.eqGtOneEqGt c (p.fn185 w 0)).1, (𝓛.eqGtOneEqGt c (p.fn185 w 1)).1)) =
      Φ fun g k => p.window w y (g, c, k.1) k.2 := by
  let f3 : BoolCube 𝓛.T → (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.fn212 w y) k.2
  have h6 : ∀ sl : BoolCube 𝓛.T → (𝓛.fn293 × 𝓛.fn290) × BoolCube (𝓛.l + 1) → F,
      ((∀ g s j, p.eqGt22 c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.fn212 w y n) ↔ sl = f3 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [f3, hs]
      · exact h0 g s j (by simp [eqGt22, elimEq_inl_eq_src, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [f3, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [f3, hs]; rfl
      · simp [eqGt22, elimEq_inl_eq_src, hs] at h
  unfold Struct67.fn237
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_indic_eq_mul_eq2 f3 fun sl => Φ fun g k =>
    k.2.elim (p.boolCubeImpField (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [eqGt_abbrev_bool_finAbbrev hp hψ hγ sl rfl, ← mul_assoc, indic_mul_indic_eq_indic_and, ← indic_eq_indic (h6 sl)]
  rfl
end ImpSrcImp

end
end CoreLib.Counting

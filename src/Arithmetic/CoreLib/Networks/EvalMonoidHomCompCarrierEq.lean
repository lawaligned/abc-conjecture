module

public import Arithmetic.CoreLib.Networks.TypeEqGt
public import Arithmetic.CoreLib.Networks.FintypeDecidableAllEqEqOne

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSTypeEqGt

def carrierEqAbsEqGt {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def evalMonoidHomCompCarrierEq {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : carrierEqAbsEqGt T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (carrierEqAbsEqGt T).subtype

theorem eq_gt_eq4 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : eq7 c T n τ (fun v k => e k v (z v (σ k))) = eq7 c T n τ z := by
  have x2 (v : V) : abs3 (c v) (fun k => e k v (z v (σ k))) = abs3 (c v) (z v) := by
    rw [← abs_eq_gt_eq (c v) (z v) σ]
    exact funext fun _ => abs_eq_abs fun k => by rw [hc]
  by_cases h : ∀ v, abs3 (c v) (z v) = τ v
  · rw [eq_powerOf _ _ h, eq_powerOf _ _ fun v => (x2 v).trans (h v), powerOf, powerOf,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [eq_zero53 _ _ h, eq_zero53 _ _ fun h' => h fun v => (x2 v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BitIdx} {E : Finset ℝ} {j n : ℕ}
  {s : ImpImp4 BitIdx ρ κ} {τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ}

def reflProdCongrArrowCongr (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (StructVariableDef ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem reflProd_absInl_eq_absInl (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties I j) (v : BoolAbbrevFinset E) :
    reflProdCongrArrowCongr g (absInlFalse4 s I E j r i ω v) = absInlFalse4 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem eq_gt_reflProd_eq (g : Equiv.Perm (Fin (2 ^ j))) (z : BoolAbbrevFinset E → StructVariableDef ρ κ I j) :
    eq21 s I E j (fun v => reflProdCongrArrowCongr g (z v)) = eq21 s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = absInlFalse4 s I E j r i ω ↔ (fun v => reflProdCongrArrowCongr g (z v)) = absInlFalse4 s I E j r i (g • ω) := by
    simp only [funext_iff, ← reflProd_absInl_eq_absInl, Equiv.apply_eq_iff_eq]
  by_cases hz : z = absInlFalse4 s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → StructVariableDef ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => reflProdCongrArrowCongr (g k))

theorem eq_gt_move_mem (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ carrierEqAbsEqGt (eqGtEq7 s I E j n τ) :=
  eq_gt_eq4 σ (fun k _ => reflProdCongrArrowCongr (g k)) (fun k => eq_gt_reflProd_eq (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem move_eq_gt_eq (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → CMFieldProperties I j) (v : BoolAbbrevFinset E) : move σ g (fn22 s E r i ω v) =
      fn22 s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => reflProd_absInl_eq_absInl ..

theorem eq421 (b : Bool) {x x' : BoolAbbrevFinset E → Fin n → StructVariableDef ρ κ I j} (hx : eqGtEq7 s I E j n τ x ≠ 0)
    (hx' : eqGtEq7 s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := typeEq_and_eq hx
  obtain ⟨r', i', ω', ho', rfl⟩ := typeEq_and_eq hx'
  obtain ⟨σ, hσ⟩ := eq82 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (move_eq_gt_eq ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [fn248] at hk <;> simp only [fn22, absInlFalse4, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem eq_and_eq2 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties I j}
    (h : fn22 s E r i ω (.inl false) = fn22 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, fn22, absInlFalse4, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties.injective_bot_cMFieldProperties_imp (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem eq_and_eq4 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties I j}
    (h : fn22 s E r i ω (.inl true) = fn22 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, fn22, absInlFalse4, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties.injective_bot_cMFieldProperties_imp (funext (h k).2)⟩

theorem zero_lt_logRatio (j : ℕ) : 0 < logRatio j := Real.sqrt_pos.2 (by positivity)

theorem absInl_eq_absInl_eq (E : Finset ℝ) (j : ℕ) (L : ℝ) : absInlFalse6 E j L = absInlFalse (fun e : E => e * logRatio j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem neZero_eqGt_eq_gt_mul_logRatio_mul (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (h6 : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : eqGtEq7 s I E j n τ ≠ 0) : NeZeroLe (eqGtEq7 s I E j n τ) (fun e : E => e * logRatio j) (M * logRatio j)
      (carrierEqAbsEqGt (eqGtEq7 s I E j n τ)) (evalMonoidHomCompCarrierEq _) where
  ne := h
  zeroLe4 := mul_nonneg h6 (zero_lt_logRatio j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (zero_lt_logRatio j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (zero_lt_logRatio j).le⟩
  aux40 x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := typeEq_and_eq hx
    obtain ⟨r', i', ω', -, rfl⟩ := typeEq_and_eq hx'
    obtain ⟨rfl, rfl⟩ := eq_and_eq2 ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := typeEq_and_eq hx
    obtain ⟨r', i', ω', -, rfl⟩ := typeEq_and_eq hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [fn22, absInlFalse4, ← hi]
    rw [CMFieldProperties.eq555 (hmono _ (le_of_mul_le_mul_right hee (zero_lt_logRatio j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := eq421 b hx hx'
    ⟨⟨_, eq_gt_move_mem σ g⟩, hg⟩

end CoreLib.Networks.NSTypeEqGt

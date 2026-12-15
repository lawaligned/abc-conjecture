module

public import Arithmetic.CoreLib.Networks.ElimEqGtInlInr

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSDivEqNone
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : FintypeDecidableEqFintypeDecidableEqFintype B}

theorem aux_eq_aux_and (t : Imp5 D Z' W') {S : fn2 B Z' W' V X'} {T : fn2 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : Imp5 D Z W, (∀ b, t'.aux32 b = t.aux32 b) ∧ (∀ i, t'.fn227 i = t.fn227 i) ∧
      ExistsImpEq (t.impEqNoneSum S) (t'.impEqNoneSum T) := by
  let t' : Imp5 D Z W :=
    { fn297 := t.fn297, field97 := t.field97, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, fn206 X' t.eqGtEqGtDef p → fn206 X t'.eqGtEqGtDef p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, ExistsImpEq.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {fn297 field97 : Type} {Dc : D.J → Type} [Fintype fn297] [Nonempty fn297] [Fintype field97] [Nonempty field97]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def eq34 (l : B → Fin n → fn297) (x : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.nodeDefEq j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem inl_inr_inl_eq (T : fn2 B Z W V X) (z : B → Fin n → Z × fn297) (w : B → Fin n → W)
    (x : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) : (eqNoneImp D fn297 field97 Dc T).powerOf n z w x =
      if x = eq34 (fun b i => (z b i).2) x ∧
          ∀ a, D.impOption a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.powerOf n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [fn2.powerOf, eqNoneImp, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def eqFinImp (u : B → (Fin n → Z × fn297) → Fin n → W) (θ : B → (Fin n → Z × fn297) → ℚ)
    (φ : D.J → (∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) :
    Imp5 D (Fin n → Z) (Fin n → W) where
  fn297 := Fin n → fn297
  field97 := Fin n → field97
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def absInlEq27 (u : B → (Fin n → Z × fn297) → Fin n → W) (θ : B → (Fin n → Z × fn297) → ℚ)
    (φ : D.J → (∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) :
    ∀ p, (Fin n → eqGtEqGtEq D fn297 field97 Dc X (.inl p)) → fn206 (fun v => Fin n → X v) (eqFinImp u θ φ x₀).eqGtEqGtDef p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def eqOneInvFun : (B → Fin n → fn297) × (B → Fin n → Z) ≃ (B → Fin n → Z × fn297) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_zero_eq_sum {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem sumIs_map_eqNone_field {P₀ : Type} (T : fn2 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × fn297) → Fin n → W) (θ : B → (Fin n → Z × fn297) → ℚ)
    {φ : D.J → (∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) → ℚ} (hφ : EqInrImp (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) :
    sumIsLeftImp (Sum.map pl id) φ (((eqNoneImp D fn297 field97 Dc T).powerOf n).fn39 u θ) x =
      (eqFinImp u θ φ x₀).impEqNoneSum (T.powerOf n) fun p => absInlEq27 u θ φ x₀ p (x (.inl p)) := by
  classical
  have eqEq21 : ∀ (l : B → Fin n → fn297) (x' : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = eq34 l x' → x' = eq34 l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [eq34, h3]
  have hnew : ∀ (l : B → Fin n → fn297) p, (Sum.map pl id p).isLeft → eq34 l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → fn297) j, φ j (eq34 l x) = (eqFinImp u θ φ x₀).η j (l (D.nodeDefEq j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [sumIsLeftImp, fn2.fn39, mul_sum, Imp5.impEqNoneSum]
  simp only [sum_zero_eq_sum]
  rw [sum_comm, ← (eqOneInvFun (B := B) (Z := Z) (fn297 := fn297) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (eq34 l x) _ (by simp), ite_eq_left (hnew l), inl_inr_inl_eq, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [inl_inr_inl_eq, ite_eq_right fun h => hx (eqEq21 l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end CoreLib.Networks.NSDivEqNone

module

public import Arithmetic.CoreLib.Networks.RecOneSomeEqRecOne

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqImpEq
open Flat (halfPerimeter)

variable (F : Flat) {q : ℕ}

abbrev Fin4 (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_fin_eq {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (Fin4 n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def eqOptionFinEqRec (n : Fin q → ℕ) (p₀ : Plane) (p : Fin q → Plane) (c : ℝ) : LabelledNetwork (Fin4 n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  arg35 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  field7 := c

variable {n : Fin q → ℕ}

def recTheoremPlane (p₀ : Plane) (p : Fin q → Plane) (c : ℝ) (ω : Fin4 n) : ∀ l, (eqOptionFinEqRec n p₀ p c).X l := Option.rec ω ω

theorem eqProp_eqOption_recTheorem (p₀ : Plane) (p : Fin q → Plane) (c : ℝ) : EqPropDecidableEq (eqOptionFinEqRec n p₀ p c) (recTheoremPlane p₀ p c) := by
  refine eqProp (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun x2 => hz (ite_eq_right x2)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem eqOption_eq (p₀ : Plane) (p : Fin q → Plane) (c : ℝ) (x) : (eqOptionFinEqRec n p₀ p c).fn149 x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def eqFinEqFinOne (n : Fin q → ℕ) (y : Fin q → U → Plane) : Network where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : Fin4 n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  field7 := 0

theorem eqSum_eqFin_fin_eq (y : Fin q → U → Plane) :
    EqSumEq (eqFinEqFinOne n y) (fun _ : Fin4 n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem eqFin_eq_zero (y : Fin q → U → Plane) (x) : (eqFinEqFinOne n y).fn149 x = 0 := (add_zero _).trans sum_const_zero

theorem twistBy_eq_exp_mul_log_card [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → Plane) (G : ℝ) :
    (Network.twistBy M y).ex F G = Real.exp (halfPerimeter y * Real.log (Fintype.card M) / G) := by
  have hT : (Network.twistBy M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [Network.ex, ite_eq_right hT, Network.twistBy_eq_halfPerimeter_mul]

theorem eqFin_eq_one (n : Fin 0 → ℕ) (y : Fin 0 → U → Plane) {G : ℝ} (hG : 0 < G) : (eqFinEqFinOne n y).ex F G = 1 := by
  have h := (eqSum_twistBy_eq_gt Unit fun _ : Unit => (0 : Plane)).aux2 (Equiv.ofUnique (Fin4 n) Unit)
  have h6 : ∀ x, (Network.twistBy Unit fun _ : Unit => (0 : Plane)).fn149 x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (eqSum_eqFin_fin_eq y).aux23 h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((eqFin_eq_zero y _).trans (h6 _).symm).le
  have h2 := h.aux23 (eqSum_eqFin_fin_eq y) (fun _ _ _ _ => rfl) fun _ => ((eqFin_eq_zero y _).trans (h6 _).symm).ge
  rw [le_antisymm (h1.le257 F hG) (h2.le257 F hG), twistBy_eq_exp_mul_log_card]
  simp

theorem eqFin_eq_twistBy_fin [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → Plane) {G : ℝ} (hG : 0 < G) :
    (eqFinEqFinOne n y).ex F G = (Network.twistBy (Fin (n 0)) (y 0)).ex F G * (eqFinEqFinOne (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((eqSum_twistBy_eq_gt (Fin (n 0)) (y 0)).mul (eqSum_eqFin_fin_eq (n := Fin.tail n) (Fin.tail y))).aux2
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × Fin4 (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have h6 : ∀ x, ((Network.twistBy (Fin (n 0)) (y 0)).mul (eqFinEqFinOne (Fin.tail n) (Fin.tail y))).fn149 x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (eqSum_eqFin_fin_eq y).aux23 h ?_ fun _ => ((eqFin_eq_zero y _).trans (h6 _).symm).le
  have h2 := h.aux23 (eqSum_eqFin_fin_eq y) ?_ fun _ => ((eqFin_eq_zero y _).trans (h6 _).symm).ge
  · rw [le_antisymm (h1.le257 F hG) (h2.le257 F hG), Network.mul_eq_mul7]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem eqFin_eq_exp_sum [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → Plane) {G : ℝ} (hG : 0 < G) :
    (eqFinEqFinOne n y).ex F G = Real.exp ((∑ r, halfPerimeter (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [eqFin_eq_one F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [eqFin_eq_twistBy_fin F n y hG, twistBy_eq_exp_mul_log_card, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem paired_eqOption_eq_exp (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : Plane) (p p' : Fin q → Plane) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (paired s (eqOptionFinEqRec n p₀' p' c') (eqOptionFinEqRec n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (halfPerimeter ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → Plane := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := eqSum_paired_eq_gt s (eqProp_eqOption_recTheorem (n := n) p₀' p' c') (eqProp_eqOption_recTheorem p₀ p c)
  have hu := (eqSum_eqFin_fin_eq (n := n) y).up (c' + c - s * Real.log (Fintype.card (Fin4 n)))
  have h6 : ∀ ω x, (paired s (eqOptionFinEqRec n p₀' p' c') (eqOptionFinEqRec n p₀ p c)).fn149 (recTheoremEqProp s (recTheoremPlane p₀' p' c') (recTheoremPlane p₀ p c) ω) =
      ((eqFinEqFinOne n y).up (c' + c - s * Real.log (Fintype.card (Fin4 n)))).fn149 x := fun ω x => by
    rw [paired_recTheorem_eq_add, eqOption_eq, eqOption_eq]
    exact (((eq_add4 _ _ x).trans (congrArg (· + _) (eqFin_eq_zero y x))).trans (zero_add _)).symm
  have h1 := hp.aux23 hu ?_ fun _ => (h6 _ _).le
  have h2 := hu.aux23 hp ?_ fun _ => (h6 _ _).ge
  · rw [le_antisymm (h1.le257 F hG) (h2.le257 F hG), Network.eq_exp_div_mul, eqFin_eq_exp_sum F hn y hG, ← Real.exp_add, ← add_div,
      log_card_fin_eq hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem eqGt_eq_gt_eqOption {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : Plane)
    (p p' : ι → Fin q → Plane) (c c' : ι → ℝ) (t t' : κ → Fin q → Plane) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (eqGt20 s (fun k => eqOptionFinEqRec n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => eqOptionFinEqRec n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (eqGt20 s (fun k => eqOptionFinEqRec n p₀ (t k) (d k)) (fun i => eqOptionFinEqRec n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (eqGt20 s (fun k => eqOptionFinEqRec n p₀ (t' k) (d' k)) (fun i => eqOptionFinEqRec n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := eqGt20 s (fun k => eqOptionFinEqRec n p₀ (t k) (d k)) (fun i => eqOptionFinEqRec n p₀ (p i) (c i)) m
  let P' := eqGt20 s (fun k => eqOptionFinEqRec n p₀ (t' k) (d' k)) (fun i => eqOptionFinEqRec n p₀ (p' i) (c' i)) m
  let x2 := eqGt20 s (fun k => eqOptionFinEqRec n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => eqOptionFinEqRec n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → Plane := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have h8 : ∀ x : Plane, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : x2.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact h8 _
    · exact h8 _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact h8 _
    · exact h8 _
    · rfl
  have h9 : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : x2.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, h9 x, rfl, h9 x]
  have h0 : x2.field7 = (1 - θ) * P.field7 + θ * P.field7 := by
    change P.field7 = _
    ring
  have h := Network.eqField_one_sub_smul F P P.y y' P.wt w' P.field7 P.field7 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end CoreLib.Networks.NSEqImpEq

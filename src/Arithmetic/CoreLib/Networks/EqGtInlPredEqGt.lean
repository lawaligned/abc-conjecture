module

public import Arithmetic.CoreLib.Networks.NotMemEqNone
public import Arithmetic.CoreLib.Networks.AddHalfPerimeterElimSub

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS2
open Network
open Flat (halfPerimeter)
variable (F : Flat) (a : Network) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem abs_eq_and_powerOf {a : Network} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (fn225 a v₀ c n k).T z ≠ 0) : abs3 c (z v₀) = k ∧ powerOf n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem pred_pow (n : ℕ) (k : M → ℕ) : (fn225 a v₀ c n k).Pred28 (pow a n) := by
  refine Pred28.aux207 (a := fn225 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, abs3 c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (abs_eq_and_powerOf hz).1

theorem le_mul18 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (fn225 a v₀ c n k).T ≠ 0) :
    (fn225 a v₀ c n k).fn243 F ≤ n * a.fn243 F :=
  (Pred28.le276 F (pred_pow a v₀ c n k) h).trans_eq (pow_eq_mul F ha n)

theorem eqGt_eq_add (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.eqGtAddEqZero v₀ g).fn149 x = a.fn149 x + g (x v₀) := by
  have : (a.eqGtAddEqZero v₀ g).fn149 x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.field7 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), fn149, add_right_comm]

variable [Fintype M]

theorem eqGt_eq_gt_eq_add_sum_mul (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (fn225 a v₀ c n k).T ≠ 0) :
    (fn225 (a.eqGtAddEqZero v₀ fun x => g (c x)) v₀ c n k).fn243 F = (fn225 a v₀ c n k).fn243 F + ∑ m, k m * g m := by
  classical
  have x2 (z : ∀ v, Fin n → a.X v) (hz : (fn225 a v₀ c n k).T z ≠ 0) :
      (pow (a.eqGtAddEqZero v₀ fun x => g (c x)) n).fn149 z = (pow a n).fn149 z + ∑ m, k m * g m := by
    refine (pow_eq_sum_eq ..).trans <| (sum_congr rfl fun i _ => eqGt_eq_add a v₀ _ _).trans ?_
    rw [sum_add_distrib, pow_eq_sum_eq, sum_eq_sum_mul_abs c (z v₀) g, (abs_eq_and_powerOf hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (fn225 (a.eqGtAddEqZero v₀ fun x => g (c x)) v₀ c n k).Pred28 ((fn225 a v₀ c n k).up (∑ m, k m * g m)) :=
    Pred28.aux207 (a := fn225 (a.eqGtAddEqZero v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((x2 z hz).trans (add_assoc ..)).le
  have h2 : ((fn225 a v₀ c n k).up (∑ m, k m * g m)).Pred28 (fn225 (a.eqGtAddEqZero v₀ fun x => g (c x)) v₀ c n k) :=
    Pred28.aux207 (b := fn225 (a.eqGtAddEqZero v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((x2 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (Pred28.le276 F h1 h) (Pred28.le276 F h2 h)).trans (add_assoc ..).symm

variable (Y : M → Network)

theorem eqRec_eq_gt_inl_add_inl_field (z : ∀ v, (a.eqRecEq v₀ c Y).X v) : (a.eqRecEq v₀ c Y).fn149 z = a.fn149 (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).field7 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.eqRecEq v₀ c Y).fn149 z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.eqRecEq v₀ c Y).wt v (z v) + a.field7 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (eqGt_eq_add a v₀ (fun x => (Y (c x)).field7) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.eqRecEq v₀ c Y).X v}

theorem pattern (hz : (fn225 (a.eqRecEq v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(eq20 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ eq20 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := abs_eq_and_powerOf hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [mem28]
  exact ne_none_iff_eq (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(eq20 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, Not_memEqNone (eq20 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem eqRec_inl_eq_gt : (fn225 (a.eqRecEq v₀ c Y) (.inl v₀) c n k).T z =
    (fn225 a v₀ c n k).T (fun v => z (.inl v)) * (piProd fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_impEq_eq_gt Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem eqRec_inl_eq_gt_inl_add_piProd : (fn225 (a.eqRecEq v₀ c Y) (.inl v₀) c n k).fn149 z =
    (fn225 a v₀ c n k).fn149 (fun v => z (.inl v)) + (piProd fun m => pow (Y m) (k m)).fn149 ξ := by
  refine (pow_eq_sum_eq (a.eqRecEq v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => eqRec_eq_gt_inl_add_inl_field a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (pow_eq_sum_eq a n _).symm (sum_field_add_sum Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem mul_piProd_eq_gt :
    ((fn225 a v₀ c n k).mul (piProd fun m => pow (Y m) (k m))).Pred28 (fn225 (a.eqRecEq v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.eqRecEq v₀ c Y).X v} (hz : (fn225 (a.eqRecEq v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, Not_memEqNone P h (z (.inr p)) ξ) :
      Not_memEqNone (eq20 (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = eq20 (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.ne_none_iff_mem i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine Pred28.pred8 ⟨(a.eqRecEq v₀ c Y).V, (a.eqRecEq v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, Not_memEqNone P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, Not_memEqNone P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((eqRec_inl_eq_gt _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((eqRec_inl_eq_gt_inl_add_piProd _ hc).trans <| Eq.symm <| (mul_eq_gt_inl_add_eq_gt ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.eq257 h2
  · have h : ∀ m, #(eq20 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (abs_eq_and_powerOf (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => notMem2 (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.eqRecEq v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (eqRec_inl_eq_gt (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def eqGtOneVariableTheorem : Network := a.eq60 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem inr_eq_gt_inl {x : ∀ v, Fin n → (eqGtOneVariableTheorem a v₀ c Y).X v}
    (hx : (fn225 (eqGtOneVariableTheorem a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (abs_eq_and_powerOf hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem eqGt_inl_eq_gt {x : ∀ v, Fin n → (eqGtOneVariableTheorem a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (fn225 (eqGtOneVariableTheorem a v₀ c Y) (.inl v₀) c n k).T x = (fn225 a v₀ c n k).T fun v => x (.inl v) := by
  have h : powerOf n (eqGtOneVariableTheorem a v₀ c Y).T x = powerOf n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem eqGt_inl_eq_gt_inl (x : ∀ v, Fin n → (eqGtOneVariableTheorem a v₀ c Y).X v) :
    (fn225 (eqGtOneVariableTheorem a v₀ c Y) (.inl v₀) c n k).fn149 x = (fn225 a v₀ c n k).fn149 fun v => x (.inl v) := by
  classical
  exact (pow_eq_sum_eq _ n x).trans ((sum_congr rfl fun i _ => eq395 ..).trans (pow_eq_sum_eq a n _).symm)

theorem eqRec_inl_pred_eqGt : (fn225 (a.eqRecEq v₀ c Y) (.inl v₀) c n k).Pred28
    ((fn225 (eqGtOneVariableTheorem a v₀ c Y) (.inl v₀) c n k).mul (piProd fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.eqRecEq v₀ c Y).X v} {x : ∀ v, Fin n → (eqGtOneVariableTheorem a v₀ c Y).X v}
      (hx : (fn225 (eqGtOneVariableTheorem a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, Not_memEqNone (eq20 (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, Not_memEqNone (eq20 (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [inr_eq_gt_inl hx, e] at hξ
  refine Pred28.pred8 ⟨(a.eqRecEq v₀ c Y).V, (a.eqRecEq v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, Not_memEqNone (eq20 (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, Not_memEqNone (eq20 (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, Not_memEqNone (eq20 μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(eq20 (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (abs3 c) (hA (.inl v₀))).symm.trans (abs_eq_and_powerOf h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(eqRec_inl_eq_gt h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (eqGt_inl_eq_gt (inr_eq_gt_inl h0)).trans (congrArg _ e),
      ((eqRec_inl_eq_gt_inl_add_piProd h hc).trans <| Eq.symm <| (mul_eq_gt_inl_add_eq_gt ..).trans <| congrArg (· + _) <|
        (eqGt_inl_eq_gt_inl ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (inr_eq_gt_inl (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (inr_eq_gt_inl (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.eq174
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => notMem (h p.1) (hp p)
    let x : ∀ v, Fin n → (eqGtOneVariableTheorem a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((eqRec_inl_eq_gt h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (eqGt_inl_eq_gt (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem piProd_eq_gt_pow_ne_zero : (piProd fun m => pow (Y m) (k m)).T ≠ 0 := piProd_ne_zero fun m => powerOf_ne_zero (hY m) _

theorem piProd_eq_gt_pow : (piProd fun m => pow (Y m) (k m)).fn243 F = ∑ m, k m * (Y m).fn243 F :=
  (piProd_eq_sum F _ fun m => powerOf_ne_zero (hY m) _).trans (sum_congr rfl fun m _ => pow_eq_mul F (hY m) _)

include ha

theorem eqRec_ne_zero : (a.eqRecEq v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (impEq_eq_eq (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem eqGt_eq_gt_le_eqRec : (a.eqGtAddEqZero v₀ fun x => (Y (c x)).fn243 F).fn243 F ≤ (a.eqRecEq v₀ c Y).fn243 F := by
  refine le175 F (a := a.eqGtAddEqZero v₀ fun x => (Y (c x)).fn243 F) ha v₀ c fun n k h => ?_
  have h0 := mul_ne_zero2 (a := fn225 a v₀ c n k) h (piProd_eq_gt_pow_ne_zero k hY)
  have hs := mul_piProd_eq_gt a v₀ c Y n k
  have h1 := (Pred28.le276 F hs h0).trans (le_mul18 F _ _ _ (eqRec_ne_zero v₀ c ha hY) (Pred28.ne_zero14 hs h0))
  rw [mul_eq_add2 F (a := fn225 a v₀ c n k) h (piProd_eq_gt_pow_ne_zero k hY), piProd_eq_gt_pow F k hY] at h1
  exact (eqGt_eq_gt_eq_add_sum_mul F a v₀ c (fun m => (Y m).fn243 F) h).trans_le h1

theorem eqRec_le_eqGt_inl :
    (a.eqRecEq v₀ c Y).fn243 F ≤ ((eqGtOneVariableTheorem a v₀ c Y).eqGtAddEqZero (.inl v₀) fun x => (Y (c x)).fn243 F).fn243 F := by
  have hB : (eqGtOneVariableTheorem a v₀ c Y).T ≠ 0 := by
    classical
    exact Pred28.ne_zero14 (pred77 ..) ha
  refine le175 F (eqRec_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := eqRec_inl_pred_eqGt a v₀ c Y n k
  have h0 : (fn225 (eqGtOneVariableTheorem a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    Pred28.ne_zero14 hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := Pred28.le276 F hs h
  rw [mul_eq_add2 F h0 (piProd_eq_gt_pow_ne_zero k hY), piProd_eq_gt_pow F k hY] at h1
  exact (h1.trans_eq (eqGt_eq_gt_eq_add_sum_mul F _ _ _ (fun m => (Y m).fn243 F) h0).symm).trans
    (le_mul18 F ((eqGtOneVariableTheorem a v₀ c Y).eqGtAddEqZero (.inl v₀) fun x => (Y (c x)).fn243 F) (.inl v₀) c hB h0)

omit ha hY in
theorem eqGt_inl_pred_eqGt {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → Plane) (g : a.X v₀ → ℝ) :
    ((a.eq60 v₀ c q).eqGtAddEqZero (.inl v₀) g).Pred28 ((a.eqGtAddEqZero v₀ g).eq60 v₀ c q) :=
  Pred28.aux207 (a := (a.eq60 v₀ c q).eqGtAddEqZero (.inl v₀) g) (b := (a.eqGtAddEqZero v₀ g).eq60 v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((eqGt_eq_add ..).trans <| Eq.symm <| (eq395 (a.eqGtAddEqZero v₀ g) v₀ c q z).trans <| (eqGt_eq_add ..).trans <|
      congrArg (· + _) (eq395 a v₀ c q z).symm).le

end CoreLib.Networks.NS2

module

public import Arithmetic.CoreLib.Networks.EqGtDefImpFintypeImp
public import Arithmetic.CoreLib.Networks.AbsInlEq2
public import Arithmetic.CoreLib.Networks.ZeroLtAndLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSDivEqNone
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : FintypeDecidableEqFintypeDecidableEqFintype B} {ε γ₀ G : ℝ} {R : Set Plane}
  (F : Flat) (hD : D.And3 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.absEqNodePos b ⊆ R)

def elimEqGtPosElim (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, pos_mem hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.fn267 j), pos_mem hR _⟩) fun j => ⟨D.fn200 j, mem9 hD hc hR j⟩))

theorem comp_elimEq_eq_elimPos (y : V → R) : Subtype.val ∘ elimEqGtPosElim hD hc hR y = D.elimPosElimEqGt (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_pullback_inl_div (hG : 0 < G) (ψ : ImpFintypeDecidableEq (R ⊕ D.J) B G) {F' : ImpZeroImp (R ⊕ D.J)} (hF' : ψ.ImpFintypeDecidableEqFintypeImp F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.pullback .inl).I b fun h : {h // elimEqGtNodeAbbrev D h = b} => eqGtDefImpFintypeImp hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // elimEqGtNodeAbbrev D h = b} => Sum.map (elimEqGtPosElim hD hc hR y) id (elimEqGtInlInr D h)) +
        ∑ j, F'.d (.inr j) (.inl (eqGtDefImpFintypeImp hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.le_add_sum hG hF' b
    (fun h : {h // elimEqGtNodeAbbrev D h = b} => Sum.map (elimEqGtPosElim hD hc hR y) id (elimEqGtInlInr D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (elimEqGtNodeAbbrev D) fun h =>
    F'.d (Sum.map (elimEqGtPosElim hD hc hR y) id (elimEqGtInlInr D h)) (.inl (eqGtDefImpFintypeImp hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.eq_zero44 _

include hD in
theorem sub_eq_gt_le (t : D.J → Set.Icc (0 : ℝ) 1) : sub2 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.nodeDefEq]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {fn297 field97 : Type} {Dc : D.J → Type} [Fintype fn297] [Nonempty fn297] [Fintype field97] [Nonempty field97]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem icc_zero_one_mul (hG : 0 < G) {T : fn2 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (isHomogeneousSubOne2 : Real.log (Fintype.card fn297) = lam) (hM : Real.log (Fintype.card field97) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.fn115 j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h6 : ∀ j, ρ + lam * (D.fn115 j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : ImpFintypeDecidableEq (R ⊕ D.J) B G) (hψ : ψ.ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, mul6 (D.absEqNodePos b) + M * ∑ j, D.fn115 j +
        ((ψ.pullback .inl).val T y + lam * ∑ b, subSub hD hc hR (ψ.pullback .inl) t b) - κ * sub2 D (fun j => t j) -
        ρ * ∑ j, (D.fn115 j + lam) ≤ ψ.val (eqNoneImp D fn297 field97 Dc T) (Sum.map (elimEqGtPosElim hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.aux404 hG
  have h8 : 0 ≤ lam := isHomogeneousSubOne2 ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : Plane) q := fun p q => by
    have h9 : F'.pullback Sum.inl = F.toImpZeroImp.pullback Subtype.val :=
      ImpZeroImp.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← ImpZeroImp.pullback_eq, h9, ImpZeroImp.pullback_eq, F.eqDist]
  have h10 : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.fn115 j + t * ((lam - κ) * D.γ j) - (ρ * D.fn115 j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (eqGtDefImpFintypeImp hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (elimEqGtPosElim hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (elimEqGtPosElim hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine aux382 F' _ _ _ (fun t => .inl (eqGtDefImpFintypeImp hD hc hR (fun _ => t) (.inr j))) (hD.zeroLt12 j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.zeroLe3 j)) hρ.le h8 (h6 j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using h10
  refine ⟨t, le_trans ?_ (eq_gt_inl_add D fn297 field97 Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_pullback_inl_div hD hc hR hG ψ hF' y t) h8
  have h3 := mul_le_mul_of_nonneg_left (sub_eq_gt_le hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.fn115 j + t j * ((lam - κ) * D.γ j) - (ρ * D.fn115 j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (eqGtDefImpFintypeImp hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.fn115 j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.fn115 j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (eqGtDefImpFintypeImp hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show eqGtDefImpFintypeImp hD hc hR (fun _ => t j) (.inr j) = eqGtDefImpFintypeImp hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.pullback .inl).val T y = ψ.val T fun v => Sum.map (elimEqGtPosElim hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [subSub, sub2, sum_sub_distrib] at h3 ⊢
  rw [isHomogeneousSubOne2, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem zero_lt_and_log_of_exists_zero (hD : D.And3 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.fn115 j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.fn115 j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.fn115 j := by
  have x2 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => x2.eventually_ge_atTop (ρ + lam * (D.fn115 j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, x3⟩ := ((eventually_gt_atTop 0).and (h1.and (zero_lt_and_log hρ))).exists
  choose d hd using fun j => x3 ((lam - κ) * D.γ j / D.fn115 j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.zeroLe3 j)) (hD.zeroLt12 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section aux230
variable {n : ℕ} (u : B → (Fin n → Z × fn297) → Fin n → W) (θ : B → (Fin n → Z × fn297) → ℚ)
  (φ : D.J → (∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → eqGtEqGtEq D fn297 field97 Dc X p)

private theorem log_card_imp_eq_card_mul_log (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_eqFin_aux_eq : ∑ b, (eqFinImp u θ φ x₀).aux32 b =
    n * (Real.log (Fintype.card fn297) * ∑ b, mul6 (D.absEqNodePos b) + Real.log (Fintype.card field97) * ∑ j, D.fn115 j) := by
  have h1 : Real.log (Fintype.card (eqFinImp u θ φ x₀).fn297) = n * Real.log (Fintype.card fn297) := log_card_imp_eq_card_mul_log ..
  have h2 : Real.log (Fintype.card (eqFinImp u θ φ x₀).field97) = n * Real.log (Fintype.card field97) := log_card_imp_eq_card_mul_log ..
  simp only [Imp5.aux32, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem mul_sumEq_le_eqFin (hD : D.And3 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card field97) + (Real.log (Fintype.card fn297) - κ) * D.γ j / D.fn115 j) (i : D.C) :
    κ * n * D.sumEqDef i ≤ (eqFinImp u θ φ x₀).fn227 i := by
  have h1 : Real.log (Fintype.card (eqFinImp u θ φ x₀).fn297) = n * Real.log (Fintype.card fn297) := log_card_imp_eq_card_mul_log ..
  have h2 : Real.log (Fintype.card (eqFinImp u θ φ x₀).field97) = n * Real.log (Fintype.card field97) := log_card_imp_eq_card_mul_log ..
  have h3 : ∀ j, Real.log (Fintype.card ((eqFinImp u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_card_imp_eq_card_mul_log ..
  simp only [Imp5.fn227, h1, h2, h3, FintypeDecidableEqFintypeDecidableEqFintype.sumEqDef, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.zeroLt12 j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.zeroLt12 j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end aux230

theorem comp_le_halfPerimeter (y : V → Plane) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → convexHullRangeDef y) :
    F.g (Subtype.val ∘ y') ≤ Flat.halfPerimeter y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [ImpZeroImp.g, F.impFintypeDecidableEqFintypeImp _ _ fun u => h.elim u, zero_div]
    exact zero_le_halfPerimeter y
  · exact (F.le_halfPerimeter _).trans (halfPerimeter_le_halfPerimeter _ _ fun v => (y' v).2)

theorem impEq_powerOf_ne_zero {T : fn2 B Z W V X} {y : V → Plane} (h0 : T ≠ 0) (hy : 0 < Flat.halfPerimeter y) (hD : D.And3 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.absEqNodePos b ⊆ convexHullRangeDef y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : ImpFintypeDecidableEq (convexHullRangeDef y) B (Flat.halfPerimeter y)),
      And2 F (fun b => convexHull ℝ (D.absNodeEqAnd (fun j => t j) b)) ψ →
        e₀ + κ * sub2 D (fun j => t j) ≤ ψ.val T (subset_convexHullDefSet y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : Imp5 D (Fin n → Z) (Fin n → W), t.impEqNoneSum (T.powerOf n) ≠ 0 ∧ (∀ i, κ * n * D.sumEqDef i ≤ t.fn227 i) ∧
      ∑ b, t.aux32 b + n * (e₀ - ε') ≤ F.val (defSumLogStruct (t.impEqNoneSum (T.powerOf n)) (D.elimPosElimEqGt y)) := by
  have hc : Convex ℝ (convexHullRangeDef y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((halfPerimeter_eq_halfPerimeter y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (halfPerimeter_eq_gt_eq_zero 0))
  obtain ⟨l₀, hl₀⟩ := of_exists3 F hD hc hR hγ hy T (subset_convexHullDefSet y) hκ (by positivity : 0 < ε' / 3) h
  have x2 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, h6, h8, x3⟩ :=
    ((eventually_gt_atTop 0).and ((x2.eventually_ge_atTop κ).and (x2.eventually_ge_atTop l₀))).exists
  replace h8 : κ ≤ Real.log l := h8
  replace x3 : l₀ ≤ Real.log l := x3
  have hsum : 0 ≤ ∑ j, (D.fn115 j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.zeroLt12 j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, x4⟩ : ∃ ρ > 0, ρ * ∑ j, (D.fn115 j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.fn115 j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := zero_lt_and_log_of_exists_zero hD h8 hρ
  have : NeZero l := ⟨h6.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := impFintype_inl_and_le F.toImpZeroImp Subtype.val hy (comp_le_halfPerimeter F y) (subset_convexHullDefSet y v₀)
    (eqNone_field_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (elimEqGtPosElim hD hc hR (subset_convexHullDefSet y)) id)
    (Real.log l * ∑ b, mul6 (D.absEqNodePos b) + Real.log m * ∑ j, D.fn115 j + (e₀ - ε')) fun n u θ φ hn hφ x5 => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 x5
      have heq := sumIs_map_eqNone_field T (elimEqGtPosElim hD hc hR (subset_convexHullDefSet y)) u θ hφ x₀
      have hact : (eqFinImp u θ φ x₀).impEqNoneSum (T.powerOf n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (mul_sumEq_le_eqFin u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toImpZeroImp.defSum_le_defSum_comp Sum.inl _ _ (fun _ _ => 1) (absInlEq27 u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [sum_eqFin_aux_eq, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have x6 := comp_elimEq_eq_elimPos hD hc hR (subset_convexHullDefSet y)
      exact (congrArg (fun p => F.val (defSumLogStruct _ p)) x6).trans_le h1.le
  obtain ⟨t, ht⟩ := icc_zero_one_mul F hD hc hR (fn297 := Fin l) (field97 := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (subset_convexHullDefSet y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) h8 hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.pullback Sum.inl).ImpFintypeDecidableEqFintypeImp F.toImpZeroImp Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right x3 (sum_nonneg fun b (_ : b ∈ univ) => zero_le_subSub F hD hc hR hγ hψ' t b)
  linarith

theorem powerOf_eq_powerOf3 (T : fn2 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.powerOf q).powerOf n z w x = T.powerOf (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [fn2.powerOf]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem powerOf_ne_zero2 {T : fn2 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.powerOf n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => powerOf_ne_zero hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end CoreLib.Networks.NSDivEqNone

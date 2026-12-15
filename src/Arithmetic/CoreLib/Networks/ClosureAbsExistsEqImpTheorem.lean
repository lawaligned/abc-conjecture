module

public import Arithmetic.CoreLib.Networks.StructPlaneEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks

open Classical in
def fn126 (p : Prop) : ℚ := if p then 1 else 0

theorem eq_one11 {p : Prop} (h : p) : fn126 p = 1 := ite_eq_left h
theorem eq_zero85 {p : Prop} (h : ¬p) : fn126 p = 0 := ite_eq_right h
theorem ne_zero_iff2 {p : Prop} : fn126 p ≠ 0 ↔ p := by simp [fn126]
theorem zero_eq_mul3 {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = fn126 p * c := by
  by_cases h : p <;> simp [fn126, h]
theorem and_eq_mul (p q : Prop) : fn126 (p ∧ q) = fn126 p * fn126 q := by
  by_cases h : p <;> by_cases h' : q <;> simp [fn126, h, h']
theorem eq_prod {J : Type} [Fintype J] (p : J → Prop) : fn126 (∀ j, p j) = ∏ j, fn126 (p j) := by
  classical
  simp only [fn126, Fintype.prod_boole]
  congr
theorem sum_eq_mul_eq {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, fn126 (j = a) * f j = f a := by
  classical
  simp [fn126]
theorem sum_eq_mul_eq2 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, fn126 (a = j) * f j = f a := by
  classical
  simp [fn126]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → Plane} {y' : V' → Plane}

def EqImpEqImpEq (y : V → Plane) (y' : V' → Plane) (z : Plane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def closureAbsExistsEqImpTheorem (X : V → Type) (X' : V' → Type) (y : V → Plane) (y' : V' → Plane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, EqImpEqImpEq y y' z K}

theorem EqImpEqImpEq.mem61 {z : Plane} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : EqImpEqImpEq y y' z K) : K ∈ closureAbsExistsEqImpTheorem X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem eq_gt_mul_mem {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ closureAbsExistsEqImpTheorem X X' y y') (h' : K' ∈ closureAbsExistsEqImpTheorem X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ closureAbsExistsEqImpTheorem X X' y y' := mul_mem h h'

theorem eq_gt_prod_mem {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ closureAbsExistsEqImpTheorem X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ closureAbsExistsEqImpTheorem X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem eq_gt_mem_closureAbs3 (c : ℚ) : (fun _ _ => c) ∈ closureAbsExistsEqImpTheorem X X' y y' :=
  EqImpEqImpEq.mem61 (z := 0) fun _ _ _ _ _ _ => rfl

theorem eq_gt_mem_closureAbs4 {J : Type} [Finite J] (z : J → Plane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, EqImpEqImpEq y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => fn126 (P x x')) ∈ closureAbsExistsEqImpTheorem X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, eq_prod]
  exact eq_gt_prod_mem _ fun j _ => EqImpEqImpEq.mem61 (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem eq_gt_mem_closureAbs2 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ closureAbsExistsEqImpTheorem X X' y y') {w : W → Plane} {w' : W' → Plane}
    (σ : Plane → Plane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ closureAbsExistsEqImpTheorem Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact EqImpEqImpEq.mem61 (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v fn94 => hφ v _ _ (fn94 ▸ h₁)) fun v fn94 => hφ' v _ _ (fn94 ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact eq_gt_mul_mem h h'

theorem eq_gt_mem_closureAbs {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ closureAbsExistsEqImpTheorem X X' y y') :
    (fun x' x => K x x') ∈ closureAbsExistsEqImpTheorem X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact EqImpEqImpEq.mem61 (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact eq_gt_mul_mem h h'

theorem eqImp_and_eq_prod {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ closureAbsExistsEqImpTheorem X X' y y') (Z : Finset Plane) {z₀ : Plane}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : Plane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, EqImpEqImpEq y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, EqImpEqImpEq y y' z K →
      ∃ A : Plane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, EqImpEqImpEq y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases eqGt5 : z ∈ Z
    · exact single K z eqGt5 hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v fn94 => absurd (fn94 ▸ hy v) eqGt5) fun v fn94 => absurd (fn94 ▸ hy' v) eqGt5
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem mem_closureAbs_iff_exists [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ closureAbsExistsEqImpTheorem X X' y y' ↔ ∃ S : FintypePlaceImp ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := eqImp_and_eq_prod h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset Plane), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v fn94 => h₁ v (Subtype.ext fn94))
                fun v fn94 => h₂ v (Subtype.ext fn94) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact eq_gt_prod_mem _ fun z _ => EqImpEqImpEq.mem61 (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v fn94 => h₁ v (fn94 ▸ S.hp v)) fun v fn94 => h₂ v (fn94 ▸ S.hp' v)

theorem of_exists_fintypePlace [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : FintypePlaceImp ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ closureAbsExistsEqImpTheorem X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, mem_closureAbs_iff_exists.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := mem_closureAbs_iff_exists.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem Network.pred23 {a b : Network} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ closureAbsExistsEqImpTheorem a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.fn149 x ≤ b.fn149 x') :
    a.Pred28 b := by
  obtain ⟨S, h, h'⟩ := (of_exists_fintypePlace (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.fn149 x ≤ b.fn149 x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem Network.Eq16.ne_zero14 {a b : Network} (h : a.Eq16 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem Network.eq236 (F : Flat) (G : ℝ) {a b : Network} (h : a.Eq16 b) (h' : b.Eq16 a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.ne_zero14 hb h0
    simp only [Network.ex, h0, hb, ite_true]
  · have hb := h.ne_zero14 h0
    simp only [Network.ex, h0, hb, ite_false, le_antisymm (h.le276 F h0) (h'.le276 F hb)]

theorem reflTransGen_eq_gt {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end CoreLib.Networks

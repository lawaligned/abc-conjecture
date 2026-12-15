module

public import Arithmetic.CoreLib.Networks.DefSumAddHalfPerimeterInsert

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFn3
open Flat (halfPerimeter)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def eqEq21 (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_eq_ite {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem existsImp_eqEq [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : ExistsImpEq S (eqEq21 w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, fn15, eqEq21, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem eq120 {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : eqEq21 w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem eqEq_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    eqEq21 w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [eqEq21, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem defSum_eqEq_le_defSum {Q : Type} (F : ImpZeroImp Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (defSumLogStruct (eqEq21 w f') y') ≤ F.val (defSumLogStruct (eqEq21 w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π h6 x2 using h'
  have merge : F.val (defSumLogStruct (eqEq21 w f') (y ∘ π)) ≤ F.val (defSumLogStruct (eqEq21 w f) y) := by
    rw [← F.push']
    refine F.eq52 (existsImp_eqEq w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (h6 p' x x' hx)
    · refine sum_congr rfl fun x _ => ite_eq_ite ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.le_add_sum_log_card (eqEq21 w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := eq120 hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases x2 p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.eq_zero44, mul_zero]

scoped instance fintypeQuotientInst (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def fn190 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def eqGtDefImpSetoid (G : Flat) (w : Ω → ℚ) (y : P → Plane) (κ : P → Setoid Ω) : ℝ :=
  G.val (defSumLogStruct (eqEq21 w fun p => Quotient.mk (κ p)) y)

def fn137 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def fn269 (y : P → Plane) (S : Finset P) : ℝ := mul6 (y '' S)

omit [Fintype Ω] in
theorem zero_le26 (s : Setoid Ω) : 0 ≤ fn190 s := Real.log_natCast_nonneg _

theorem le87 {s s' : Setoid Ω} (h : s ≤ s') : fn190 s' ≤ fn190 s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [fn190, h0, Nat.cast_zero, Real.log_zero]
    exact zero_le26 s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem eq197 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    fn137 κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem eq219 (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    fn137 κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem le117 (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : fn137 κ N σ p ≤ κ p := by
  unfold fn137
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem le137 {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ fn137 κ N σ p := by
  unfold fn137
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem empty_eq (κ : P → Setoid Ω) (σ : Setoid Ω) : fn137 κ ∅ σ = κ := by
  funext p
  simp [fn137]

omit [Fintype Ω] [Fintype P] in
theorem insert_eq3 (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    fn137 κ (insert q N) σ = fn137 (fn137 κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [fn137]

omit [Fintype P] [DecidableEq P] in
theorem halfPerimeter_eq_gt_eq (y : P → Plane) (S : Finset P) : (halfPerimeter fun v : S => y v) = fn269 y S := by
  rw [halfPerimeter_eq_mul_range2, fn269, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem le_halfPerimeter2 {y : P → Plane} {S : Finset P} {y' : P' → Plane} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    fn269 y S ≤ halfPerimeter y' :=
  halfPerimeter_eq_gt_eq y S ▸ halfPerimeter_le_halfPerimeter _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem halfPerimeter_le {y : P → Plane} {S : Finset P} {y' : P' → Plane} (h : ∀ i, ∃ p ∈ S, y p = y' i) : halfPerimeter y' ≤ fn269 y S :=
  halfPerimeter_eq_gt_eq y S ▸ halfPerimeter_le_halfPerimeter _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem eqGt_le_eqGt [Nonempty P] {y : P → Plane} {y' : P' → Plane} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : eqGtDefImpSetoid G w y' κ' ≤ eqGtDefImpSetoid G w y κ := by
  refine defSum_eqEq_le_defSum G.toImpZeroImp w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem eqGt_le_eqGt5 [Nonempty P] (y : P → Plane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    eqGtDefImpSetoid G w y κ' ≤ eqGtDefImpSetoid G w y κ :=
  eqGt_le_eqGt G w fun p => .inr ⟨p, rfl, h p⟩

theorem defSum_eqEq_eq_eqGt [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → Plane) :
    G.val (defSumLogStruct (eqEq21 w f) y) = eqGtDefImpSetoid G w y fun p => Setoid.ker (f p) :=
  le_antisymm (defSum_eqEq_le_defSum G.toImpZeroImp w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (defSum_eqEq_le_defSum G.toImpZeroImp w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem eqGt_le_zero (y : P → Plane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : eqGtDefImpSetoid G w y κ ≤ 0 := by
  have h1 : eqGtDefImpSetoid G w y κ ≤ eqGtDefImpSetoid G w (fun _ : Unit => y u) fun _ => κ u := eqGt_le_eqGt G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.impFintypeDecidableEqFintypeImp _ _ fun _ _ => rfl).le

end CoreLib.Networks.NSFn3

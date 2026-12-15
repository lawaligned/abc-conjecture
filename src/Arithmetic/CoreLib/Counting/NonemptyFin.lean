module

public import Arithmetic.CoreLib.Counting.OptionBoolOption

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure Fin2 (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  fn225 : ∀ b : J → Fin 3 → ℕ, (∀ y, Pred8 (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma nonempty_fin (π : Equiv.Perm J) : Nonempty (Fin2 π) := by
  obtain ⟨a, σ, a1, a2, a3, x2, x3⟩ := eq566 π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (x2 s y).1, fun s y => (x2 s y).2.1, fun s y => (x2 s y).2.2.1,
    fun s y => (x2 s y).2.2.2, x3⟩

namespace Fin2
variable {π : Equiv.Perm J} (C : Fin2 π) {k : ℕ}

def OneLtOne (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := invFunEncodeLemma_prj k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma eq_iff_one_eq (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma ne14 {s y} (h : C.OneLtOne s y) : C.σ s y ≠ y := fun e => by simp [OneLtOne, e] at h
lemma oneLt_iff_not_oneLt {s y} (h : C.σ s y ≠ y) : C.OneLtOne s (C.σ s y) ↔ ¬ C.OneLtOne s y := by
  simp only [OneLtOne, C.inv, Ne, C.eq_iff_one_eq] at h ⊢; omega
lemma indic_oneLt_add_indic (s y) : (indic (C.OneLtOne s y) + indic (C.OneLtOne s (C.σ s y)) : F) = indic (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.OneLtOne s y := fun t => C.ne14 t h
    simp [h, this]
  · by_cases t : C.OneLtOne s y <;> simp [C.oneLt_iff_not_oneLt h, h, t]
lemma eq_cond_inv (hk : card J ≤ 2 ^ k) (y b i) : fn155 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  encode_invFun_eq_prj ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma some_eq_indic_oneLt (hk : card J ≤ 2 ^ k) (e s y b) :
    fn222 e (C.u k y) (some (s, b)) = indic (C.OneLtOne s (cond b y (C.σ s y))) := by
  cases b <;> simp [fn222, C.eq_cond_inv hk, OneLtOne, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma indic_oneLt_eq_indic (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    fn18 e₁ (C.u k y) s (indic (C.OneLtOne s y)) = fn18 e₁ (C.u k z) s (indic (C.OneLtOne s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, invFunEncodeLemma_prj k (C.a i j) t = invFunEncodeLemma_prj k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← injective_encode_eq_prj.eq_iff, encode_invFun_eq_prj ((C.lt ..).trans_le hk), encode_invFun_eq_prj ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.eq_iff_one_eq s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.OneLtOne s y <;> by_cases b : C.OneLtOne s z <;>
    simp only [funext_iff, fn18, indic_eq_one_iff, a, b, ite_true, ite_false, extend_zero_eq_extend, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold OneLtOne at a b <;> grind

end Fin2

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure Struct22 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma Struct22.actOn {c : J → Option (Bool × Fin τ) → F} (h : Struct22 c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def fn142 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × finBool R w → F) (p : (J × fn290 R) × boolOptionBoolFin R τ w) : F :=
  eq22 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (fn222 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma eq586 (h : Struct22 c π) (C : Fin2 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × finBool R w → F}
    (h1 : ∀ j, Pred8 (Fintype.equivFin J j) (fn155 (u j) true) (fn155 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : eqGt12 (fn142 e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [eq218] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, mulPowLe2, mulPow2, cardFinPowLePow, addMulAddFieldAdd, -⟩ := aux517 h3 (z, .inl false) t
      rw [funext_iff] at mulPow2 addMulAddFieldAdd
      rcases s with (_ | _) | s
      · exact absurd rfl cardFinPowLePow
      · rw [← (h.tag z j t mulPowLe2).1 fun i => mulPow2 (.inr i)]
        exact ((extend_zero_eq_extend e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 addMulAddFieldAdd p).symm
      · simpa [fn142, eq22] using mulPow2 (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.fn225 fun z => fn155 (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [fn155, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (eq_invFun (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (eq_invFun (this _ i)) j)

lemma impExists_bool_eq_gt (h : Struct22 c π) (C : Fin2 π) :
    ImpExistsAnd (fun p : J × Bool => c p.1 none = 1) (fun p => indic p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (indic (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (eq_of_impExists_oneLt (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [Fin2.u])
  rintro ⟨y, b⟩ t
  have t' := (h.actOn (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.actOn y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.actOn y).2 t)
  have := h.tag z _ t₁ ((h.actOn y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma eq_of_impExists_eq2 (hk : card J ≤ 2 ^ k) (C : Fin2 π) (m : J → Bool × finBool R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (fn255 : J → V) :
    ImpExistsAnd (fun y => indic (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => indic (C.OneLtOne s y))
      (fun y => Sum.elim (fun i => (indic (some (s, o) = i) : F)) (fn18 e₁ (C.u k y) s (indic (C.OneLtOne s y)))) fn255 ↔
    ∀ y, indic (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → fn255 y = fn255 (C.σ s y) := by
  refine eq_of_impExists_oneLt (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := aux517 (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.indic_oneLt_eq_indic e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.OneLtOne s y <;> simp [C.oneLt_iff_not_oneLt n', a]

lemma eqGt_eq_indic_eq (hk : card J ≤ 2 ^ k) (h : Struct22 c π) (C : Fin2 π) (m : J → Bool × finBool R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    eqGt12 (fn142 e₁ e₂ e₃ c (C.u k) m) = indic (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [eq218]
  refine indic_eq_indic ?_
  rw [impExists_oneLt_iff_impExists (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (indic_eq_one_iff.1 (this.symm.trans (indic_eq_one_iff.2 rfl))).symm), Option.forall]
  refine (and_iff_right (impExists_bool_eq_gt e₂ h C)).trans ?_
  simp only [Function.comp_def, fn142, eq22, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.some_eq_indic_oneLt hk, C.indic_oneLt_add_indic, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (eq_of_impExists_eq2 e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (extend_zero_eq_extend e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((eq_of_impExists_eq2 e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((eq_of_impExists_eq2 e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma inr_inl_true_eq (hk : card J ≤ 2 ^ k) (C : Fin2 π) (m : J → Bool × finBool R w → F) (y s o) :
    fn142 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      indic (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [fn142, eq22, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.some_eq_indic_oneLt hk, C.indic_oneLt_add_indic]
lemma inr_inl_false_eq_indic_oneLt (hk : card J ≤ 2 ^ k) (C : Fin2 π) (m : J → Bool × finBool R w → F) (y s o) :
    fn142 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = indic (C.OneLtOne s y) := by
  simp only [fn142, eq22, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.some_eq_indic_oneLt hk]
lemma inl_true_eq_none (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × finBool R w → F) (y b) :
    fn142 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end CoreLib.Counting.HeightTransfer

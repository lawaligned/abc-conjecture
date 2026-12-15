module
public import Support.NSExistsFinsetLe.EqZeroMin
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace NSAux31.indicTrueEq
open NSExistsFinsetLe
set_option linter.unusedSectionVars false

abbrev listBoolCubeFin (u : ℕ) := List (BoolCube u × Fin u)
def def6 {u} (b : ZMod 2) (p : BoolCube u) : BoolCube (u + 1) := Fin.cons b p
def lift {u} (L : listBoolCubeFin u) : listBoolCubeFin (u + 1) := L.map fun l => (def6 0 l.1, l.2.succ)
def fn25 : ∀ u, listBoolCubeFin u
  | 0 => []
  | u + 1 => (def6 1 0, 0) :: lift (fn25 u)
def eqGt19 : ∀ u, listBoolCubeFin u
  | 0 => []
  | u + 1 => lift (eqGt19 u) ++ (def6 1 1, 0) :: lift (fn25 u)
def absZeroEq4 : ∀ u, listBoolCubeFin u
  | 0 => []
  | u + 1 => (def6 1 1, 0) :: lift (absZeroEq4 u)
def val : ∀ {u}, BoolCube u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}
lemma def_add_def_eq (a b) (p q : BoolCube u) : def6 a p + def6 b q = def6 (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma aux513 {P : BoolCube (u + 1) → Prop} (h0 : ∀ p, P (def6 0 p)) (h1 : ∀ p, P (def6 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma def_zero_eq (p : BoolCube u) : val (def6 0 p) = val p := by simp [val, def6]
lemma def_one_eq_pow (p : BoolCube u) : val (def6 1 p) = 2 ^ u + val p := by simp [val, def6, ZMod.val_one]
lemma one_add_one_zMod : (1 + 1 : ZMod 2) = 0 := by decide
lemma eq538 (p : BoolCube u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : BoolCube (u + 1)) = def6 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using aux513 <;> simp only [e, def_add_def_eq, one_add_one_zMod, zero_add, def_zero_eq, def_one_eq_pow, pow_succ] <;>
      grind
lemma zero_eq_zero4 : val (0 : BoolCube u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def fn263 : listBoolCubeFin u → (BoolCube u → α) → BoolCube u → α
  | [], it => it
  | l :: L, it => fn263 L (eqZeroMin l it)
lemma add_eq23 (L L' : listBoolCubeFin u) (it : BoolCube u → α) : fn263 (L ++ L') it = fn263 L' (fn263 L it) := by
  induction L generalizing it <;> simp [fn263, *]
lemma struct_key (L L' : listBoolCubeFin u) (it : BoolCube u → α) (h : Struct10 key (L ++ L') it) :
    Struct10 key L' (fn263 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma eq_gt_eqZero_def (l : BoolCube u × Fin u) (it : BoolCube (u + 1) → α) (b) :
    (fun p => eqZeroMin (def6 0 l.1, l.2.succ) it (def6 b p)) = eqZeroMin l fun p => it (def6 b p) := by
  ext p; simp only [eqZeroMin, def_add_def_eq, add_zero]; rfl
lemma lift_def_eq_gt (L : listBoolCubeFin u) (it : BoolCube (u + 1) → α) (b p) :
    fn263 (lift L) it (def6 b p) = fn263 L (fun p => it (def6 b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [fn263, ← eq_gt_eqZero_def]; exact ih _
lemma struct_key_eq_gt (L : listBoolCubeFin u) (it : BoolCube (u + 1) → α) (b) (h : Struct10 key (lift L) it) :
    Struct10 key L fun p => it (def6 b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [def_add_def_eq, add_zero] using h.1 (def6 b p), eq_gt_eqZero_def l it b ▸ ih _ h.2⟩
lemma eqZero_def_one_zero (x p : BoolCube u) (it : BoolCube (u + 1) → α) :
    eqZeroMin (def6 1 x, 0) it (def6 0 p) = min (it (def6 0 p)) (it (def6 1 (p + x))) := by
  simp only [eqZeroMin, def_add_def_eq, zero_add]; exact if_pos rfl
lemma zeroZeroEq (x p : BoolCube u) (it : BoolCube (u + 1) → α) :
    eqZeroMin (def6 1 x, 0) it (def6 1 p) = max (it (def6 1 p)) (it (def6 0 (p + x))) := by
  simp only [eqZeroMin, def_add_def_eq, one_add_one_zMod]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma eqZero_eq4 (l) (it : BoolCube u → α) (p) : ∃ q, eqZeroMin l it p = it q := by
  unfold eqZeroMin; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma eq584 (L : listBoolCubeFin u) (it : BoolCube u → α) (p) : ∃ q, fn263 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (eqZeroMin l it); exact (eqZero_eq4 l it q).imp fun _ => e.trans
lemma eq572 (L : listBoolCubeFin u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : BoolCube u → α) (p) :
    ∃ q, it p = fn263 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = eqZeroMin l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [eqZeroMin, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def LeImpLeDefBitIdx (it : BoolCube u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def BitIdx (it : BoolCube u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma fn251 {L : listBoolCubeFin u} (ih : ∀ it : BoolCube u → α, BitIdx it → LeImpLeDefBitIdx (fn263 L it)) (it : BoolCube (u + 1) → α)
    (h0 : BitIdx fun p => it (def6 0 p)) (h1 : BitIdx fun p => it (def6 1 p))
    (h : ∀ t p q, t ≤ it (def6 0 p) → t ≤ it (def6 1 q)) : LeImpLeDefBitIdx (fn263 (lift L) it) := by
  intro p q
  induction p using aux513 with
  | h0 p =>
    induction q using aux513 with
    | h0 q => simpa only [def_zero_eq, lift_def_eq_gt] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := eq584 L (fun p => it (def6 0 p)) p
      obtain ⟨_, e'⟩ := eq584 L (fun p => it (def6 1 p)) q
      rw [lift_def_eq_gt, lift_def_eq_gt, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using aux513 with
    | h0 q => rw [def_zero_eq, def_one_eq_pow]; have := eq538 q; omega
    | h1 q => simpa only [def_one_eq_pow, lift_def_eq_gt, add_le_add_iff_left] using ih _ h1 p q

lemma leImp_of_boolCube (u) : ∀ it : BoolCube u → α, BitIdx it → LeImpLeDefBitIdx (fn263 (fn25 u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : BoolCube u, val p < 2 ^ u := fun p => by have := eq538 p; omega
    refine fn251 ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [eqZero_def_one_zero, zeroZeroEq, add_zero, le_min_iff, le_max_iff, H, def_zero_eq, def_one_eq_pow]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma LeImpLeDefBitIdx.fn35 {it : BoolCube u → α} (h : LeImpLeDefBitIdx it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := eq538 p; omega)⟩

lemma leImp_eqGt (u) : ∀ it : BoolCube u → α, LeImpLeDefBitIdx (fn263 (eqGt19 u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [eqGt19, add_eq23]
    refine fn251 (leImp_of_boolCube u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (def6 0 p)).fn35 t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (def6 1 p)).fn35 t <;>
      simp only [eqZero_def_one_zero, zeroZeroEq, le_min_iff, le_max_iff, lift_def_eq_gt, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := eq538 p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := eq538 p; omega⟩
    · have := eq538 p; have := eq538 q; omega

lemma eq_of_boolCube (hk : Monotone key) (u) : ∀ it : BoolCube u → α, LeImpLeDefBitIdx it → Struct10 key (absZeroEq4 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (def6 0 p) ≤ it (def6 1 q) := fun p q => h _ _ (by
      rw [def_zero_eq, def_one_eq_pow]; have := eq538 p; omega)
    rw [show eqZeroMin (def6 1 1, 0) it = it from funext (aux513 (fun p => by rw [eqZero_def_one_zero, min_eq_left (le ..)])
      fun p => by rw [zeroZeroEq, max_eq_left (le ..)])] at h2
    have h6 := ih _ (fun p q e => h _ _ (by rwa [def_zero_eq, def_zero_eq])) (struct_key_eq_gt _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [def_one_eq_pow, def_one_eq_pow]; omega)) (struct_key_eq_gt _ _ 1 h2)
    have cr : ∀ p q, key (it (def6 0 p)) = key (it (def6 1 q)) → it (def6 0 p) = it (def6 1 q) :=
      fun p q e => by
        have a := hk (h (def6 0 p) (def6 0 (0 + 1)) (by
          rw [def_zero_eq, def_zero_eq]; have := eq538 p; have := eq538 (0 : BoolCube u); rw [zero_eq_zero4] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (def6 1 0) (def6 1 q) (by rw [def_one_eq_pow, def_one_eq_pow, zero_eq_zero4]; omega))
        have d := h1 (def6 1 0)
        simp only [def_add_def_eq, one_add_one_zMod] at d
        exact (h6 _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact aux513 (fun p => aux513 (h6 p) (cr p)) fun p =>
      aux513 (fun q e => (cr q p e.symm).symm) (g1 p)

theorem aux353 : NSExistsFinsetLe.ExistsListBoolCube := by
  intro u
  have lm : ∀ u, (fn25 u).length = u := fun u => by induction u <;> simp [fn25, lift, *]
  have eqGtInlLemmaImp : ∀ u, (absZeroEq4 u).length = u := fun u => by induction u <;> simp [absZeroEq4, lift, *]
  have boolCubeImpField : ∀ u, (eqGt19 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [eqGt19, lift, lm]; nlinarith
  have fn255 : ∀ {u} {L : listBoolCubeFin u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have h6 : ∀ u, ∀ l ∈ fn25 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [fn25]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, fn255 ih⟩
  have elimEqGtCondEqGt : ∀ u, ∀ l ∈ eqGt19 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [eqGt19]
    | succ u ih => exact List.forall_mem_append.2 ⟨fn255 ih, List.forall_mem_cons.2 ⟨rfl, fn255 (h6 u)⟩⟩
  refine ⟨eqGt19 u ++ absZeroEq4 u, by rw [List.length_append, eqGtInlLemmaImp]; nlinarith [boolCubeImpField u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := eq572 _ (elimEqGtCondEqGt u) it p; obtain ⟨q, e'⟩ := eq572 _ (elimEqGtCondEqGt u) it q
    rw [e, e']; exact eq_of_boolCube hk u _ (leImp_eqGt u it) (struct_key _ _ _ h) p q
  · induction eqGt19 u ++ absZeroEq4 u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := eqZero_eq4 l it p; obtain ⟨q, e'⟩ := eqZero_eq4 l it q
      rw [e, e']; exact h p q

end NSAux31.indicTrueEq

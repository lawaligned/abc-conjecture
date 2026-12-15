module

public import Arithmetic.CoreLib.Counting.EqGtElimOfFieldCard
public import Support.NSAux.IndicTrueEq.LeImpLeDefBitIdx

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def fn267 (u : Fin n ⊕ K → F) : ℕ := encode fun i => u (.inl i)
def iffLtDef (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ fn267 u < fn267 v then u else v
def fn188 (u : Fin n ⊕ K → F) := toLex (fn267 u, Fintype.equivFin _ u)
lemma eq_iff_eq2 {u v : Fin n ⊕ K → F} : fn188 u = fn188 v ↔ u = v :=
  ⟨fun h => by simpa [fn188] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma eqZero_eq_gt_eq {u} (l : BoolCube u × Fin u) (it : BoolCube u → Fin n ⊕ K → F)
    (h : ∀ p, fn267 (it p) = fn267 (it (p + l.1)) → it p = it (p + l.1)) :
    eqZeroMin l (fun p => fn188 (it p)) = fun p => fn188 (iffLtDef (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [eqZeroMin, iffLtDef]
  rcases lt_trichotomy (fn267 (it p)) (fn267 (it (p + l.1))) with k | k | k
  · have : fn188 (it p) ≤ fn188 (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : fn188 (it (p + l.1)) ≤ fn188 (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ fn267 (it p) < fn267 (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma eq_indic_iff_eq {a : F} {p : Prop} : a = indic p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, indic_eq_one_eq2]⟩

lemma mul_add_card_add {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : Unary b) (hu : ∀ k, Unary (u · k))
    (fn94 : ∀ k, Unary (v · k)) (ho : ∀ k, Unary (o · k)) : fn163 (13 * (n + card K + 1)) fun x =>
      indic ((fn267 (u x) = fn267 (v x) → u x = v x) ∧ o x = iffLtDef (b x = 0) (u x) (v x)) := by
  have w : ∀ t, Unary fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => Unary.aux45 _
  have c := fun (c : F) t => Counting.NS181.mul_add_one_eq4 n (fun i => (hu (.inl i)).eq_gt_eq_gt2 Sum.inl)
    (fun i => (fn94 (.inl i)).eq_gt_eq_gt2 Sum.inl) (Unary.const c) (w t)
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic (c 0 0) (add_eq_gt_indic (c 1 1) (add_eq_gt_indic
    (one_eq_gt_indic (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (one_eq_gt_indic (w 0) (hb.eq_gt_eq_gt2 Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (card_mul_eq_gt fun k => add_eq_gt_indic
      (one_eq_gt_indic (w 2) ((hu k).eq_gt_eq_gt2 Sum.inl) ((fn94 k).eq_gt_eq_gt2 Sum.inl) fun a b c => a = 1 → b = c) (add_eq_gt_indic
      (one_eq_gt_indic (w 3) ((ho k).eq_gt_eq_gt2 Sum.inl) ((hu k).eq_gt_eq_gt2 Sum.inl) fun a b c => a = 1 → b = c)
      (one_eq_gt_indic (w 3) ((ho k).eq_gt_eq_gt2 Sum.inl) ((fn94 k).eq_gt_eq_gt2 Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![indic (fn267 (u x) < fn267 (v x)), indic (fn267 (u x) ≤ fn267 (v x)), indic (fn267 (u x) = fn267 (v x)),
      indic (b x = 0 ↔ fn267 (u x) < fn267 (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, iffLtDef]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, eq_indic_iff_eq, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ fn267 (u x) < fn267 (v x)) ∧ (_ ↔ fn267 (u x) < fn267 (v x) ∨ fn267 (u x) = fn267 (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize fn267 (u x) = A, fn267 (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma eq_indic_struct_eq {T σ : ℕ} (ly : List (BoolCube (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → BoolCube σ → Fin n ⊕ K → F), (∀ q k, Unary (it · q k)) → ∃ Θ : (BoolCube T → ι → F) → GroupRing,
    field30 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = indic (Struct10 (fun a => (ofLex a).1) ly fun p =>
        fn188 (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, monoBool.loc eq_gt_one2, fun x _ => by simp [Struct10]⟩
  | cons l boolCubeImpField ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (BoolCube σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => Unary.aux45 _
    let a : BoolCube T := fun i => l.1 (i.castAdd σ)
    let a' : BoolCube σ := fun i => l.1 (i.natAdd T)
    have z : Unary fun x : BoolCube T × (ι ⊕ Option (BoolCube σ × (Fin n ⊕ K))) → F => x (0, .inr none) := Unary.aux45 _
    refine ⟨_, field182 (eq_gt_elim_of_field_card (field_add_eq_gt (field_eq_gt_prod (add_eq_gt_indic (one_eq_gt_indic z z z fun a _ _ => a = 0)
      (card_mul_eq_gt fun q : BoolCube σ => mul_add_card_add (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).eq_gt_eq_gt2 fun i => (0, .inl i)) (fun k => (hi (q + a') k).eq_gt_eq_gt2 fun i => (a, .inl i))
      fun k => Unary.aux45 (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [Unary.aux45 _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : BoolCube T → Option (BoolCube σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_indic_eq_indic, indic_mul_indic_eq_indic_and, add_zero, Sum.elim_inl, Sum.elim_inr, hx, Struct10, eq_iff_eq2]
    have ap : ∀ p : BoolCube (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine Counting.NS181.sum_indic_eq_indic (fun g o => o.elim 0 fun o =>
      iffLtDef (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨h6, h8⟩ => ?_, fun ⟨h6, h8, h9⟩ => ?_⟩
    · have h9 := fun p : BoolCube (T + σ) => (h6 fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (h9 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(h6 g).1, congrFun ((h6 g).2 q).2 k]
      · rw [eqZero_eq_gt_eq l _ fun p => (h9 p).1]
        convert h8 using 3 with p
        rw [(h9 p).2, ap]; rfl
    · subst h6
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := h8 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [eqZero_eq_gt_eq l _ h8] at h9
        convert h9 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem fintypeFin2 : FintypeFinImpTagImp := fun ι J finAbbrevEq Kv _ _ _ σ T ad tag val tendstoAtTop ht fn94 => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, monoBool.loc eq_gt_one2, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow tendstoAtTop, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ BoolCube τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : BoolCube τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := indicTrueEq.aux353 (T + τ)
  let q := (Fintype.equivFin finAbbrevEq).symm
  obtain ⟨Θ, h6, h8⟩ := eq_indic_struct_eq ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, fn94 _ _])
  refine ⟨Θ, monoBool.mono h6 ?_, fun x hx => (h8 x hx).trans (indic_eq_indic ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card finAbbrevEq + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card finAbbrevEq + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [eq_iff_eq2]
  simp only [fn188, ofLex_toLex, fn267, Sum.elim_inl, Comp.injective_encode_eq_prj.eq_iff, hd.forall]
  have : ∀ u v : finAbbrevEq → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem fintypeTag : FintypeTagImp := fun ι J finAbbrevEq Kv _ _ _ σ tag val tendstoAtTop ht fn94 => by
  obtain ⟨Θ, h1, h2⟩ := fintypeFin2 ι J finAbbrevEq Kv σ 0 nofun tag val tendstoAtTop ht fn94
  refine aux524 (aux523 (eq_gt_eq_gt11 (eq_gt_eq_gt_of_pow_mul h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end CoreLib.Counting

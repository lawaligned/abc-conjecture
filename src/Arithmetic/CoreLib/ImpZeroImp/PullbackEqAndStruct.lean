module

public import Arithmetic.CoreLib.ImpZeroImp.StructAndPullbackInl
public import Arithmetic.CoreLib.ImpZeroImp.PullbackInlEqAndStructLeSum

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace ImpZeroImp
variable {P : Type} (F : ImpZeroImp P)

def MemStructTheorem (O : Option MemSetImp) (F : ImpZeroImp P) : Prop := ∀ O' ∈ O, F.Struct19 O'

private theorem MemStructTheorem.pullback {Q : Type} {O : Option MemSetImp} {F : ImpZeroImp P} (hF : F.MemStructTheorem O) (f : Q → P) :
    (F.pullback f).MemStructTheorem O := fun O' h => Struct19.pullback (hF O' h) f

private theorem memStruct_and_pullback_inl {Z Ω : Type} [Fintype Ω] {O : Option MemSetImp} (hF : F.MemStructTheorem O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.MemStructTheorem O ∧ G.pullback Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : ImpZeroImp (P ⊕ Z), G.MemStructTheorem O ∧ G.pullback Sum.inl = F ∧
      ∀ x : Struct33 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullback (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.pullback_inl_eq_and_struct_le_sum w hw hw1 σ).imp fun _ h => ⟨by simp [MemStructTheorem], h⟩
    | some O =>
      exact (F.struct_and_pullback_inl O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, eqEq21, hle⟩ := ext
  refine ⟨G, hG, eqEq21, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (defSumLogStruct (allEq (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.pullback_eq]
  rfl

private noncomputable def oneZero (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem fn71 {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def eqEq16 : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def elimZeroEqGtOne : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem eqEq_elim_oneZero_le (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (eqEq16 a) (Sum.elim id (oneZero N ω) a) ≤ F.elimZeroEqGtOne a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [eqEq16, elimZeroEqGtOne, F.eq_zero44]
  · simp only [eqEq16, elimZeroEqGtOne, oneZero, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.eq_zero44 p).trans_le (F.zero_le22 p q)]

private theorem memStruct_and_pullback_inl_eq_and_le {O : Option MemSetImp} (hF : F.MemStructTheorem O) {N : ℕ} (hN : 0 < N) :
    ∃ G : ImpZeroImp (P ⊕ P × P × ℝ), G.MemStructTheorem O ∧ G.pullback Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.elimZeroEqGtOne a + F.d (eqEq16 a) (eqEq16 b) + F.elimZeroEqGtOne b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, eqEq21, hle⟩ := F.memStruct_and_pullback_inl hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (oneZero N)
  refine ⟨G, hG, eqEq21, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.eqEq_elim_oneZero_le N ω a
    have hb := F.eqEq_elim_oneZero_le N ω b
    have t₁ := F.le_add4 (Sum.elim id (oneZero N ω) a) (eqEq16 a) (Sum.elim id (oneZero N ω) b)
    have t₂ := F.le_add4 (eqEq16 a) (eqEq16 b) (Sum.elim id (oneZero N ω) b)
    rw [F.eq137] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := fn71 hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, oneZero, apply_ite (F.d p), apply_ite (F.d · q), F.eq_zero44, hs] at h₁ h₂
    have hd := F.zero_le22 p q
    constructor <;> nlinarith

theorem memStruct_and_pullback_inl_eq_and_mem (O : Option MemSetImp) (hF : F.MemStructTheorem O) :
    ∃ G : ImpZeroImp (P ⊕ P × P × ℝ), G.MemStructTheorem O ∧ G.pullback Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG eqEq21 x3 h6 using fun n : ℕ => F.memStruct_and_pullback_inl_eq_and_le hF n.succ_pos
  obtain ⟨H, hH, x2⟩ := aux232 (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => x3 n a b⟩
  have h8 : H.pullback Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← eqEq21 n]
    rfl
  refine ⟨H, fun O' h => x2 O' (.of_forall fun n => hG n O' h), h8, fun p q r hr => ?_⟩
  have h9 : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_eq_gt7 hH _ _) h9 fun n => (h6 n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_eq_gt7 hH _ _) fun n => (h6 n p q r hr).2
  have fn103 := H.le_add4 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.pullback_eq, h8] at fn103
  constructor <;> linarith

private inductive AbsGeodPtDef (P : Type) : Type
  | of (p : P)
  | geodPt (a b : AbsGeodPtDef P) (r : ℝ)

private def AbsGeodPtDef.depth : AbsGeodPtDef P → ℕ
  | .of _ => 0
  | .geodPt a b _ => max a.depth b.depth + 1

private def AbsGeodPtDef.absEqGtAbsGeodPt : AbsGeodPtDef P → P
  | .of p => p
  | .geodPt a _ _ => a.absEqGtAbsGeodPt

private def AbsGeodPtDef.aux26 (n : ℕ) : AbsGeodPtDef P → AbsGeodPtDef P ⊕ AbsGeodPtDef P × AbsGeodPtDef P × ℝ
  | .of p => .inl (.of p)
  | .geodPt a b r => if max a.depth b.depth + 1 ≤ n then .inl (.geodPt a b r) else .inr (a, b, r)

private theorem AbsGeodPtDef.aux_eq_inl {n : ℕ} {t : AbsGeodPtDef P} (h : t.depth ≤ n) : t.aux26 n = .inl t := by
  cases t with
  | of p => rfl
  | geodPt a b r => exact ite_eq_left h

private def Eq9 (n : ℕ) (H K : ImpZeroImp (AbsGeodPtDef P)) : Prop :=
  ∀ x : Struct33 (AbsGeodPtDef P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem Eq9.eq300 {n : ℕ} {H K : ImpZeroImp (AbsGeodPtDef P)} (h : Eq9 n H K) {a b : AbsGeodPtDef P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (defSumLogStruct _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem aux265 {O : Option MemSetImp} (n : ℕ) (H : {H : ImpZeroImp (AbsGeodPtDef P) // H.MemStructTheorem O}) :
    ∃ K : {H : ImpZeroImp (AbsGeodPtDef P) // H.MemStructTheorem O}, Eq9 n K.1 H.1 ∧
      ∀ a b : AbsGeodPtDef P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.geodPt a b r) = r * H.1.d a b ∧ K.1.d (.geodPt a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, eqEq21, h6⟩ := H.1.memStruct_and_pullback_inl_eq_and_mem O H.2
  refine ⟨⟨G.pullback (AbsGeodPtDef.aux26 n), hG.pullback _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : AbsGeodPtDef.aux26 n ∘ x.y = Sum.inl ∘ x.y := funext fun v => AbsGeodPtDef.aux_eq_inl (hx v)
    rw [← eqEq21]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (AbsGeodPtDef.geodPt a b r).aux26 n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [pullback_eq, hnew, AbsGeodPtDef.aux_eq_inl (show a.depth ≤ n by omega),
      AbsGeodPtDef.aux_eq_inl (show b.depth ≤ n by omega)]
    exact h6 a b r hr

theorem pullback_eq_and_memStruct (O : Option MemSetImp) (hF : F.MemStructTheorem O) :
    ∃ (Q : Type) (G : ImpZero Q) (i : P → Q), G.toImpZeroImp.pullback i = F ∧ G.toImpZeroImp.MemStructTheorem O := by
  choose next h8 h6 using aux265 (P := P) (O := O)
  let S : ℕ → {H : ImpZeroImp (AbsGeodPtDef P) // H.MemStructTheorem O} := Nat.rec ⟨F.pullback AbsGeodPtDef.absEqGtAbsGeodPt, hF.pullback _⟩ next
  have predPred : ∀ n m, n ≤ m → Eq9 n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (h8 m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, h9, x2⟩ := struct_of_exists_impZero (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (predPred _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, Eq9 n G (S n).1 := fun n x hx => by
    rw [h9]
    exact (predPred _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨AbsGeodPtDef P, ⟨G, AbsGeodPtDef.geodPt, fun a b r hr => ?_⟩, AbsGeodPtDef.of, ?_,
    fun O' h => x2 O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).eq300 ha hb, (hG _).eq300 (b := .geodPt a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).eq300 (a := .geodPt a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact h6 _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := AbsGeodPtDef.of ∘ x.y } fun _ => le_rfl

theorem pullback_eq2 : ∃ (Q : Type) (G : ImpZero Q) (i : P → Q), G.toImpZeroImp.pullback i = F :=
  let ⟨Q, G, i, h, _⟩ := F.pullback_eq_and_memStruct none (by simp [MemStructTheorem]); ⟨Q, G, i, h⟩

theorem pullback_eq_and_struct {O : MemSetImp} (hF : F.Struct19 O) :
    ∃ (Q : Type) (G : ImpZero Q) (i : P → Q), G.toImpZeroImp.pullback i = F ∧ G.Struct19 O :=
  let ⟨Q, G, i, h, h'⟩ := F.pullback_eq_and_memStruct (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end ImpZeroImp

end CoreLib

import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableImpImpFintype

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

namespace FintypeDecidableImpImpFintype

private theorem bounded2_4 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem field_eq_aeval_elim {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    field3 c x P = aeval (Sum.elim c x) P := by
  simp [field3, aeval_def, algebraMap_int_eq]

private theorem aeval_subst_eq {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (NSAlgOfSize.NSAndJumpOne.subst c P) = field3 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = field3 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [field3]
    · rintro (k | l) <;> simp [field3]
  exact RingHom.congr_fun h P

private theorem pderiv_subst_eq_subst_pderiv_inr {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (NSAlgOfSize.NSAndJumpOne.subst c P) = NSAlgOfSize.NSAndJumpOne.subst c (pderiv (Sum.inr l)
        P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add p q hp hq =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (NSAlgOfSize.NSAndJumpOne.subst c (X i)) =
        NSAlgOfSize.NSAndJumpOne.subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [NSAlgOfSize.NSAndJumpOne.subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [NSAlgOfSize.NSAndJumpOne.subst, pderiv_X]
        · simp [NSAlgOfSize.NSAndJumpOne.subst, pderiv_X, h]
    simp only [NSAlgOfSize.NSAndJumpOne.subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem eq_gt_mem_map {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ)
    (h : Not_memAevalEq (Finset.univ.map e) (fun i => NSAlgOfSize.NSAndJumpOne.subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else field3 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, fn94, x2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply fn94
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun x2 l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun x2 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderiv_subst_eq_subst_pderiv_inr, aeval_subst_eq, mul_comm]

private theorem eq_gt_elim_eqGt {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((eqGtDivEqGt ε x V A ν).A (.inl i))
      ((eqGtDivEqGt ε x V A ν).ν (.inl i)) (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((eqGtDivEqGt ε x V A ν).A (.inl i))
      ((eqGtDivEqGt ε x V A ν).ν (.inl i)) (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [eqGtDivEqGt, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem map_eq7 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : ImpFinImpFinImp ι s s' r' S)
    (k : Def5 ι s s' r') : eq22 (z.map f) k = f (eq22 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_eq5 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : ImpFinImpFinImp ι s s' r' S)
    (hf : ∀ k, f (eq22 z k) = eq22 z k) : z.map f = z := by
  cases z
  simp only [ImpFinImpFinImp.map, ImpFinImpFinImp.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section Struct7
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : Struct7 σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem kindEq_eq_zero_or (i : ℕ) : κ.kindEqOne i = 0 ∨ κ.kindEqOne i = 1 := by
  unfold Struct7.kindEqOne
  split_ifs <;> simp

omit [Fintype σ] in
private theorem one_ne_zero2 {W : ℕ} (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) (i : OptionFinOptionFinDef (σ ⊕ Fin r) r' r) : (κ.fn22 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [Struct7.fn22, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem mul_one_ne_zero {D W l' : ℕ} (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) : (κ.mul2 z D W l').1 ≠ 0 ∧ (κ.mul2 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [Struct7.mul2, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem one_natAbs_add_natAbs {W : ℕ} {S : Type} [CommRing S] (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' S)
    (hL : κ.Eq14 W) (i : OptionFinOptionFinDef (σ ⊕ Fin r) r' r) :
    (κ.fn22 z i).2.2.1.natAbs + (κ.fn22 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [Struct7.fn22, Struct7.kindEqOne] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem mul_one_natAbs_add {D W l' : ℕ} {S : Type} [CommRing S] (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' S)
    (hL : κ.Eq14 W) (hD : D ≤ W) :
    (κ.mul2 z D W l').2.2.1.natAbs + (κ.mul2 z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have h6 : κ.zeroAddMul D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold Struct7.zeroAddMul
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have h8 : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.mul2 z D W l').2.2.1.natAbs ≤ l' + κ.zeroAddMul D W := by
    simp only [Struct7.mul2]
    rcases kindEq_eq_zero_or κ (s + r) with h | h <;> rcases kindEq_eq_zero_or κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.mul2 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [Struct7.mul2, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end Struct7

private theorem card_optionFin_fin_le_mul_card_add {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (OptionFinOptionFinDef (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [OptionFinOptionFinDef, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem mul_add_le_mul_add {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem field116 (hF : AndPowLe) {a : ℕ} {G G' : ℕ → ℕ}
    (hS : NS393.Zero4.Pred28 a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ addPowAdd a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨h6, x2⟩ := hS
  obtain ⟨-, -, x3⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := x3 G h6
  have h1 : g₀ ≤ G^[1] g := h₀.trans (h6.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (x2 g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem andAnd3 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : NSEq.MvPolynomialFinPolynomial γ
    s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : AndAnd g 𝓜 I) (hg : g ≤ g') : AndAnd g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, x2, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, bounded2_4 hdl hg,
    ⟨hW.1.trans hg, fun k => bounded2_4 (hW.2 k) hg⟩, fun f => ⟨(x2 f).1.trans hg, fun k =>
        bounded2_4 ((x2 f).2 k) hg⟩, fun β => bounded2_4 (hP β) hg⟩

private theorem existsMv4 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : ExistsMvPolynomialNeZeroAnd e r t) (he : e ≤ e') (hr : r ≤ r') : ExistsMvPolynomialNeZeroAnd e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem single_add_single_bool (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem add_le_mul_add_one_mul_add (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end FintypeDecidableImpImpFintype

open FintypeDecidableImpImpFintype in
theorem fintypeDecidable41 : FintypeDecidableImpImpFintype := by
  intro hC x2 hSB x3 h6 x4 hB hF a G G' x5 hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ
      h0 hsr hr'
    hl' hD hW hsize hγ' hc' x6 x7 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, x8, x9, h8, x10⟩ :=
      x4 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := addPowMul a g
  obtain ⟨hg₀, x11, x12⟩ := field116 hF x5 x10
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, x13, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) x13
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have h9 : ∀ y : ℚ, 0 ≤ AbcStatement2.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have h10 : 0 ≤ 𝓛.height2 := by
    unfold FintypeImpFin.height2
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h9 (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement2.ht (Sum.elim 𝓛.c c' k) = 𝓛.height2 + ∑ k, AbcStatement2.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, FintypeImpFin.height2]
    ring
  have x14 : ∑ k, AbcStatement2.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcStatement2.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, x15⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨x16, h11, x17⟩ :=
    x2 hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize x7 (by omega) hν
  set P := absEqZero 𝓛 ε W D l' x V A ν span
  let arg30 : Fintype P := x16.fintype
  have h14 : card P ≤ mulAddOne6 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact h11
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      Bounded2 (mulAddMul3 (card σ + r) g W D l') n ∧ Bounded2 (mulAddMul3 (card σ + r) g W D l') d ∧
        field3 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          field3 (Sum.elim 𝓛.c c') x d * f = field3 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, x18, hnd⟩ := x17 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [field_eq_aeval_elim], by
        rw [field_eq_aeval_elim, field_eq_aeval_elim]; exact hnd⟩
  choose num den hnum hden h15 hnd using hq
  have h16 : ∀ f : P, field3 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (h15 f) f.2.1
  have h17 := hC σ γ' r g 𝓛 c' x V A hsize x7
  have x19 := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c')
      (𝓛.e.trans Function.Embedding.inl)
    (absInlEqGtRename 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => bounded2_4 (h17.1 i) (by omega))
    h17.2 x7.ne_zero (fun f => ⟨bounded2_4 (hnum f) hb2, bounded2_4 (hden f) hb2, h16 f,
        h15 f⟩)
  rcases x19 with hrel | ⟨h18, Φ, x20, x21, 𝓜, x22, x23, ϑ, v, co, sym, h19, h20, x24, h22, x25, x26⟩
  · left
    refine existsMv4 hrel x11 ?_
    rw [hsum]
    simpa only [add_zero] using mul_add_le_mul_add (K := G g₀) (K' := G' g)
        (Y := 0) h10 hΛ le_rfl x14 x12
  right
  have m2 : MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial x22) x22 :=
      fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := x26 ℚ x22 _ ϑ v m2 x24
  have fn94 : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [h19.1, h22] at h
    apply mul_left_cancel₀ (h15 f)
    rw [mul_comm, h, hnd f]
  let z := eqGtDivEqGt ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := x7.ne_zero
  let existsElimEqExistsAnd : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have h24 : ∀ k, (existsElimEqExistsAnd (eq22 z k)).elim 0 v = eq22 z k := by
    intro k
    by_cases hk : eq22 z k ∈ P
    · simp only [existsElimEqExistsAnd, dite_eq_left hk, Option.elim_some]
      exact fn94 ⟨_, hk⟩
    · simp only [existsElimEqExistsAnd, dite_eq_right hk, Option.elim_none]
      by_contra h25
      exact hk ⟨Ne.symm h25, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : Struct7 σ s 𝓛.s r, κ.Regular z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.eqEq16 z ∨ (∃ i, y = κ.leadDefEq z i) ∨ y = (κ.mul2 z D W l').1 / (κ.mul2 z D W l').2.1 ∨
        ∃ i, y = (κ.fn22 z i).1 / (κ.fn22 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have h26 : {κ : Struct7 σ s 𝓛.s r | κ.Regular z W}.Finite :=
    (x3 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : Struct7 σ s 𝓛.s r | κ.Regular z W}
  let f3 : Fintype ψ := h26.fintype
  have hgmem : ∀ κ : ψ, (κ.1.mul2 z D W l').1 / (κ.1.mul2 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (mul_one_ne_zero (D := D) (l' := l') κ.1 z hx κ.2).1
      (mul_one_ne_zero (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have h27 : ∀ (κ : ψ) i, (κ.1.fn22 z i).1 ≠ 0 → (κ.1.fn22 z i).1 / (κ.1.fn22 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (one_ne_zero2 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : ImpOptionImp Φ (Bool × Bool) ψ (OptionFinOptionFinDef (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.mul2 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.mul2 z D W l').2.2.2),
      fun κ i => if h : (κ.1.fn22 z i).1 = 0 then none else
        some (sym ⟨_, h27 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.fn22 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.fn22 z i).2.2.2)⟩
  let 𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map existsElimEqExistsAnd, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.fn22 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.fn22 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, h27 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.fn22 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.fn22 z i).2.2.2) := fun κ i h => dite_eq_right h
  have h28 : 𝒩.name.map (fun o => o.elim 0 v) = eqGtDivEqGt ε x V A ν :=
    map_eq5 (fun y => (existsElimEqExistsAnd y).elim 0 v) z h24
  have s3 : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := x6
      point := x7
      normal := hN.1
      names := h28
      named := by
        intro k φ hk
        have hk' : existsElimEqExistsAnd (eq22 z k) = some φ := (map_eq7 existsElimEqExistsAnd z k).symm.trans hk
        by_cases h : eq22 z k ∈ P
        · rw [show existsElimEqExistsAnd (eq22 z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show existsElimEqExistsAnd (eq22 z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, x7.aevalEqGtEq, Or.inr (Or.inl rfl)⟩, fn94 _⟩
      etale := ⟨.inr ⟨_, eq_gt_mem_map 𝓛.c 𝓛.e 𝓛.R _ x7.etale, Or.inr (Or.inr (Or.inl rfl))⟩, fn94 _⟩
      span := ⟨.inr ⟨_, eq_gt_elim_eqGt ε x x7.ne_zero V A ν span x15,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, fn94 _⟩
      field151 := fun κ => κ.2.1
      existsEqEqEq := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, fn94 _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, fn94 _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.fn22 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      elimOneRealSome := by
        intro κ
        have hg := mul_one_ne_zero (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.mul2 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.mul2 z D W l').1
          rw [fn94]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.fn22 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.fn22 z i).2.1 * v (sym ⟨_, h27 κ i h⟩) = (κ.1.fn22 z i).1
            rw [fn94]
            exact mul_div_cancel₀ _ (one_ne_zero2 κ.1 z hx κ.2 i) }
  refine ⟨h18, Φ, ψ, x20, x21, f3, 𝓜, ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial x22, x22, x23 ∘ Sum.inl, 𝒩, ϑ, v,
      andAnd3 h20 x11,
    ?_, m2, ?_, ?_, x24, ?_, h28, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ mulAddOne3 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (x3 σ s 𝓛.s r W).1).trans (x3 σ s 𝓛.s r W).2
      have hE := card_optionFin_fin_le_mul_card_add (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, x9, hg₀]
    · exact (single_add_single_bool _ _ _ _ j).trans ((mul_one_natAbs_add κ.1 z κ.2.1 hD).trans (h8.trans hg₀))
    · by_cases h : (κ.1.fn22 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (single_add_single_bool _ _ _ _ j).trans ((one_natAbs_add_natAbs κ.1 z κ.2.1 i).trans
          ((add_le_mul_add_one_mul_add W D l' (card σ + r)).trans (h8.trans hg₀)))
  ·
    intro k
    refine (h19.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using mul_add_le_mul_add (K := G g₀) (K' := G' g)
        (Y := 0) h10 hΛ le_rfl x14 x12
  ·
    intro S _ c'' T Θ v' x27 x28
    obtain ⟨hT, hq', x29⟩ := x26 S c'' T Θ v' x27 x28
    have hbound : 2 * (mulAddMulAddFinFintype (card σ + r) g W D l' + 1) *
        (card P * mulAddMul3 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) x8
    exact h6 σ γ' h18 Φ ψ P s r r' δ g (mulAddMul3 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial x22) c' x23 x V A ν
      v num den co sym h20.1 h22 s3 (fun f =>
          ⟨hnum f, hden f, h15 f, by rw [fn94]; exact hnd f⟩)
      S c'' T Θ v' x27 x28 (fun i => congrFun hT i) hq'
          (fun h hh h0 => x29 h (bounded2_4 hh hbound) h0)
  ·
    intro f
    refine (x25 f).trans ?_
    rw [hsum]
    exact mul_add_le_mul_add h10 hΛ (Finset.sum_nonneg fun l _ => h9 (x l)) x14 x12
end ExplicitBounds2.NS393.FinFintypeSub

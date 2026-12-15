import Arithmetic.ExplicitBounds.FinFintypeSub.SizeDegreeSubst
import Arithmetic.ExplicitBounds.FinFintypeSub.MvPolynomial2

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.NSAddLePow
open Fintype (card)

namespace ImpFintypeDecidableImp

private theorem bounded2_4 (hB : MvPolynomialLeImp) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem bounded2_one_mvPolynomial (hB : MvPolynomialLeImp) {τ : Type} (i : τ) :
    Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded2_one_mvPolynomial2 (hB : MvPolynomialLeImp) {τ : Type} (g : ℕ) :
    Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded2_zero_mvPolynomial (hB : MvPolynomialLeImp) {τ : Type} (g : ℕ) :
    Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem map_eq7 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : ImpFinImpFinImp ι s s' r' S)
    (k : Def5 ι s s' r') : eq22 (z.map f) k = f (eq22 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem eqGt_map_aeval_eq {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : ImpFinImpFinImp ι s s' r' S) :
    (eqGtInlEqGt ι s s' r').map (aeval (R := ℤ) (eq22 z)).toRingHom = z := by
  cases z
  simp [ImpFinImpFinImp.map, eqGtInlEqGt, eq22]

private theorem leadDef_eq_aeval_leadDef (hN : FintypeDecidableEqStruct) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : Struct7 σ s s' r) {R : Type} [CommRing R] (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.leadDefEq z i = aeval (eq22 z) (κ.leadDefEq (eqGtInlEqGt (σ ⊕ Fin r) s s' r') i)) ∧
      κ.eqEq16 z = aeval (eq22 z) (κ.eqEq16 (eqGtInlEqGt (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.fn22 z i = Prod.map (aeval (eq22 z)) (Prod.map (aeval (eq22 z)) id)
        (κ.fn22 (eqGtInlEqGt (σ ⊕ Fin r) s s' r') i)) ∧
      κ.mul2 z D W l' = Prod.map (aeval (eq22 z)) (Prod.map (aeval (eq22 z)) id)
        (κ.mul2 (eqGtInlEqGt (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (eq22 z)).toRingHom
      (eqGtInlEqGt (σ ⊕ Fin r) s s' r')
  rw [eqGt_map_aeval_eq] at h
  exact h

open scoped Classical in
def existsEqSome {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : ImpFinImpFinImp ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : Def5 ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, eq22 name k = some (nm p) then X (.inr h.choose) else 0

private theorem bounded2_one_existsEq_eq (hB : MvPolynomialLeImp) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : ImpFinImpFinImp ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : Def5 ι s s' r') :
    Bounded2 1 (existsEqSome (γ := γ) name nm k) := by
  unfold existsEqSome
  split_ifs
  exacts [bounded2_one_mvPolynomial hB _, bounded2_zero_mvPolynomial hB 1]

private theorem aeval_elim_comp_existsEq {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : ImpFinImpFinImp ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h8 : ∀ k φ, eq22 name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : Def5 ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (existsEqSome name nm k) = eq22 (name.map fun o => o.elim 0 u) k := by
  rw [map_eq7]
  unfold existsEqSome
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : eq22 name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h8 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {fn290 γ Ξ S : Type} [CommRing S]

private theorem aeval_subst_eq {R : Type} [CommRing R] (θ : fn290 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : fn290 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial fn290 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : MvPolynomialLeImp) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : fn290 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (m2 : MvPolynomialBounded2Imp G y w)
    {f3 : fn290 → ℚ}
    {h6 : fn290 → S} (hy : ∀ k, aeval y (θ k) = f3 k) (hw : ∀ k, aeval w (θ k) = h6 k)
    {P Q : MvPolynomial fn290 ℤ}
    (hP : Bounded2 b P) (hQ : Bounded2 b Q) (o : Option Ξ)
    (h : aeval f3 Q * o.elim 1 (y ∘ .inr) = aeval f3 P) :
    aeval h6 Q * o.elim 1 (w ∘ .inr) = aeval h6 P := by
  have hP' := (hB fn290 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB fn290 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded2 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded2_one_mvPolynomial2 hB 1, bounded2_one_mvPolynomial hB _]
  have hE : Bounded2 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (bounded2_4 hB (Nat.le_succ _) hn)
    exact bounded2_4 hB (by omega) hs
  have h8 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : fn290 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_subst_eq θ u e he, aeval_subst_eq θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := m2 _ hE (by rw [h8 y f3 hy, h, sub_self])
  rwa [h8 w h6 hw, sub_eq_zero] at h0

private theorem elimOne_map_aeval_map (hB : MvPolynomialLeImp) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : fn290 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (m2 : MvPolynomialBounded2Imp G y w) {f3 : fn290 → ℚ} {h6 : fn290 → S} (hy : ∀ k, aeval y (θ k) = f3 k)
    (hw : ∀ k, aeval w (θ k) = h6 k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (fn94 : ∀ p, w (.inr p) = v (nm p)) (b1 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial fn290 ℤ × MvPolynomial fn290 ℤ × ℤ × ℤ) (h₁ : Bounded2 b Y.1) (h₂ : Bounded2 b Y.2.1)
    (h : ElimOneEq q b1 μ (Prod.map (aeval f3) (Prod.map (aeval f3) id) Y)) :
    ElimOneEq v b1 μ (Prod.map (aeval h6) (Prod.map (aeval h6) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval f3 Y.1 = 0 := h
    have := transfer hB hG hθ m2 hy hw h₁ (bounded2_zero_mvPolynomial hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval h6 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ m2 hy hw h₁ h₂ (some p)
      (by show aeval f3 Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval h6 Y.2.1 * w (.inr p) = aeval h6 Y.1 at this
    rwa [fn94, hp] at this

end ImpFintypeDecidableImp

open ImpFintypeDecidableImp in
theorem impFintype4 : ImpFintypeDecidableImp := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h8 m2 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h8.field151 f
  obtain ⟨h9, hbase, x2, h10⟩ := mvPolynomial3 hB σ s 𝓛.s r r' D W l' (𝒩.fn282 f) hs hl
  have hG : 2 * addMulAdd4 (card σ + r) W D l' + 2 ≤ mulAddMulAddFinFintype (card σ + r) g W D l' := by
    unfold mulAddMulAddFinFintype
    omega
  have hθ := bounded2_one_existsEq_eq (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_elim_comp_existsEq 𝒩.name nm h8.named 𝓛.c q
  rw [h8.names] at hy
  have hw := aeval_elim_comp_existsEq 𝒩.name nm h8.named c v
  obtain ⟨x3, x4, h11, h14⟩ := leadDef_eq_aeval_leadDef hN (𝒩.fn282 f) (eqGtDivEqGt 𝒩.ε x V A ν) D W l'
  obtain ⟨h15, h16, h17, h18⟩ := leadDef_eq_aeval_leadDef hN (𝒩.fn282 f) z D W l'
  have unit : ∀ P, Bounded2 (addMulAdd4 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (eq22 (eqGtDivEqGt 𝒩.ε x V A ν)) P → IsUnit (aeval (eq22 z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ m2 hy hw hP (bounded2_one_mvPolynomial2 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h8.existsEqEqEq f).1
    rw [h16]
    exact unit _ hbase p (hp.trans x4)
  · obtain ⟨p, hp⟩ := (h8.existsEqEqEq f).2 i
    rw [h15]
    exact unit _ (h9 i) p (hp.trans (x3 i))
  · have h := (h8.elimOneRealSome f).1
    rw [h14] at h
    rw [h18]
    exact elimOne_map_aeval_map hB hG hθ m2 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h8.classes f).1) _ h10.1 h10.2 h
  · have h := (h8.elimOneRealSome f).2 i
    rw [h11] at h
    rw [h17]
    exact elimOne_map_aeval_map hB hG hθ m2 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h8.classes f).2 i) _ (x2 i).1 (x2 i).2 h

end ExplicitBounds2.NS393.FinFintypeSub

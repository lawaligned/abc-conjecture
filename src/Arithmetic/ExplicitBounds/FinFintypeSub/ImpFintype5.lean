import Arithmetic.ExplicitBounds.FinFintypeSub.SizeDegreeSubst
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

namespace ImpFintypeDecidableEq2

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : FintypeImpFin σ r}
  {𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev DefFinDef (𝓛 : FintypeImpFin σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (Def5 (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def elimDefNameElim (𝓛 : FintypeImpFin σ r) {S : Type} (d : 𝓛.γ → S) (w : ImpFinImpFinImp (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    DefFinDef 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (eq22 w) t)

open Classical in
def nameElimZero (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : Def5 (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (eq22 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def fn173 (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : DefFinDef 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (nameElimZero 𝒩 nm) (X ∘ .inr))

theorem map_eq7 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : ImpFinImpFinImp ι s s' r' S)
    (k : Def5 ι s s' r') :
    eq22 (z.map f) k = f (eq22 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem bounded2_one_nameElim (k : Def5 (σ ⊕ Fin r) s 𝓛.s r') :
    Bounded2 1 (nameElimZero 𝒩 nm k) := by
  unfold nameElimZero
  cases eq22 𝒩.name k with
  | none => exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial 1]

theorem aeval_elim_comp_nameElim (hn : ∀ k φ, eq22 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : Def5 (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (nameElimZero 𝒩 nm k) =
        eq22 (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [map_eq7]
  unfold nameElimZero
  cases hk : eq22 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aeval_elim_comp_aeval (hn : ∀ k φ, eq22 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (DefFinDef 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (fn173 𝒩 nm) H) =
      aeval (elimDefNameElim 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [fn173, elimDefNameElim]
  · simp [fn173, elimDefNameElim, aeval_elim_comp_nameElim hn]
  · simp [fn173, elimDefNameElim]

theorem le_mulAdd2 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ mulAddMulAddFinFintype N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ mulAddMulAddFinFintype N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ mulAddMulAddFinFintype N g W D l' := by
  unfold mulAddMulAddFinFintype addOneMulAddDef
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (DefFinDef 𝓛 s r' Ξ) ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q)
    (hb : 2 * (b + 1) ≤ mulAddMulAddFinFintype (card σ + r) g W D l')
    (h0 : aeval (elimDefNameElim 𝓛 𝓛.c (eqGtDivEqGt 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (elimDefNameElim 𝓛 𝓛.c (eqGtDivEqGt 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (elimDefNameElim 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (elimDefNameElim 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded2 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 hP (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sub hQ)
  have hS := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul_aeval hB (fn173 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _, bounded2_one_nameElim k,
        NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _]
  have := hI _ (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by rw [mul_one]; omega) hS) (by
    rw [aeval_elim_comp_aeval h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_elim_comp_aeval h.named, map_sub] at this
  exact sub_eq_zero.mp this

def fn63 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → DefFinDef 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_elimDef_rename_eq {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : ImpFinImpFinImp (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (elimDefNameElim 𝓛 d w t) (rename (fn63 j) P) = field3 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem aux44 (h : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : Bounded2 2 (if a = b then 1 else 0 : MvPolynomial (DefFinDef 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (σ := DefFinDef 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)) hC (le_mulAdd2 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [elimDefNameElim, eq22, eqGtDivEqGt, h.point.dual, hab, this]
      · simp [elimDefNameElim, eq22, eqGtDivEqGt, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [elimDefNameElim, eq22] using h1

theorem tangent2 (h : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded2 g R) (col : κ → Def5 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, field3 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, eq22 (eqGtDivEqGt 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, field3 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * eq22 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : ImpFinImpFinImp (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (elimDefNameElim 𝓛 d w t)
        (∑ l, rename (fn63 (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, field3 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * eq22 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_elimDef_rename_eq]
    rfl
  have hB := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pderiv2 hR (.inr l))
        (fn63 (s := s) (r' := r') (Ξ := Ξ) j))
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial (.inr
          (.inl (.inl (j l))) : DefFinDef 𝓛 s r' Ξ))
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial (.inr (.inl (col l)) : DefFinDef 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _) (le_mulAdd2 g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem fn46 (h : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (fn94 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (DefFinDef 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : ImpFinImpFinImp (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (elimDefNameElim 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _))
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
            (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_card_mul_add_card_det M fun _ _ =>
                NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _))
    (le_mulAdd2 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact fn94 (nm p)

end ImpFintypeDecidableEq2

theorem impFintype5 : ImpFintypeDecidableEq2 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI fn94
  refine ⟨fun a b => ImpFintypeDecidableEq2.aux44 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, ImpFintypeDecidableEq2.fn46 h hI fn94⟩
  · exact ImpFintypeDecidableEq2.tangent2 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact ImpFintypeDecidableEq2.tangent2 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.sumFieldAnd a).1 i) fun _ => rfl
  · exact ImpFintypeDecidableEq2.tangent2 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact ImpFintypeDecidableEq2.tangent2 h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.sumFieldAnd a).2 i hi) fun _ => rfl

end ExplicitBounds2.NS393.FinFintypeSub

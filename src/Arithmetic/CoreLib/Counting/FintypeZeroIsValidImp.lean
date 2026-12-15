module

public import Arithmetic.CoreLib.Counting.FintypeZeroFinFintype

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X α1 : Type} [Fintype X] [Fintype α1]

def ExistsFintypeImpBoolImp {D : Type} [Fintype D] (𝒜 : FintypeZeroFinFintype) (c nR N : ℕ) (en : D → Bool → α1 → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → α1 → (R → F) → ℕ) (fn225 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.fn286 → 𝒜.W) → GroupRing), card R ≤ nR ∧
    EqSomeImpLeOne 𝒜.P 𝒜.k 𝒜.f fn225 V ∧
    Imp4 𝒜 c N (And3 𝒜.σ₁ fn225) V (fun ω (a : X → Λ → 𝒜.W) => indic (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, AlgPowAdd 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, And3 𝒜.σ₁ fn225 ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def ExistsFintypeNonempty (𝒜 : FintypeZeroFinFintype) (c : ℕ) (D : Type) [Fintype D] (nR N K n2 s : ℕ) (r3 Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ r3 ∧ Pred30 n2 s π ∧ ExistsFintypeImpBoolImp 𝒜 c nR N (fn37 π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def condOneCond (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def elimEqGtEqCond (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev rowBoolImp (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (elimEqGtEqCond row s) → W) → GroupRing
def ExistsBoolImp {W : Type} [Fintype W] (D j : ℕ) (p : AbbrevTriEq) (A : rowBoolImp W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → GroupRing,
    (∀ x, Struct6 D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condOneCond row side p.1) p.2) θ)
def ExistsExistsBoolAnd (𝓕 : FintypeZeroPred) (p : AbbrevTriEq) (j : ℕ) : Prop :=
  ∃ A : rowBoolImp 𝓕.W, ExistsBoolImp 𝓕.D j p A ∧ ∀ row s side, 𝓕.Pred7 (j + 1) _ (A row s side)

def elimAddOne (h β ld : ℕ) (s : Tri) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev triImpBool (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : Tri, H → (Bool × Fin β ⊕ (Bool × G) × Fin (elimAddOne (card H) β ld s) → W) → GroupRing
def ImpBoolFin {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : AbbrevTriEq) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : triImpBool W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, Struct6 D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (elimAddOne (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def ExistsImpBoolAdd (𝓕 : FintypeZeroPred) (p : AbbrevTriEq) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : triImpBool 𝓕.W H G β ld, ImpBoolFin 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.Pred7 (j + 1) _ (A s v)
def condOneDef {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def exists2 {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : FintypeZeroPredImpGroupRing) (Λ : Type) (cl f3 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → GroupRing,
      ExistsFintypeImpGroupRingCard (c * (card J + 1)) (condOneDef f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, indic (∀ j, x (a j) (cl j) = x (b j) (f3 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, indic (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def ExistsLamLe : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (BoolCube k), exists2 f₁ d β ld lam

def FintypeZeroFinFintype.LeLe (𝒜 : FintypeZeroFinFintype) (hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def ExistsFintypeZeroIsValid (hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : FintypeZeroFinFintype) nR N K n2 s (B : ℕ) (r3 Φ : ℝ), 𝒜.IsValid → 𝒜.LeLe hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * n2 < 2 ^ s → r3 ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.fn65 c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ r3 → ExistsFintypeNonempty 𝒜 c D nR N K n2 (s + f) r3 Φ →
    ExistsFintypeNonempty (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * n2) s (w * r3) (l * Φ + c' * r3 ^ 2)
def FintypeZeroIsValidImp (hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : FintypeZeroFinFintype) (nR N K n2 s B : ℕ), 𝒜.IsValid → 𝒜.LeLe hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * n2 < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → ExistsFintypeNonempty 𝒜 0 D nR N K n2 (s + f * I) B (B ^ 2) →
    ∃ Γ : Struct51 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      ExistsFintypeNonempty { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * n2) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def ExistsGeFintype : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BoolCube k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    FintypeZeroIsValidImp (fun 𝓕 p j => ExistsExistsBoolAnd 𝓕 p j ∧ ExistsImpBoolAdd 𝓕 p j fl β ld) D c f e

end
end CoreLib.Counting.NSAux

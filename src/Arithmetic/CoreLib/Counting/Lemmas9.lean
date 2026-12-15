module

public import Arithmetic.CoreLib.Counting.FintypeImpGroupRing
import Arithmetic.CoreLib.Counting.AbsEqSome

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section

def Exists2 (D i : ℕ) (p : AbbrevTriEq) (u m : ℕ) {X A : Type} [Fintype A] (f : X → GroupRing) (f' : X → A → GroupRing)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → GroupRing) (I : Y → U → Prop) (g : Y → U → Tri → GroupRing),
    card U ≤ u ∧ (∀ y, SupportedBetween 0 i (L y)) ∧ ∑ y, nrm D (L y) ≤ 2 ^ m ∧ (∀ y v, Struct6 D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, indic (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → Tri, indic (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, indic (n x a = k) * f' x a

namespace Exists2
variable {D i u u' m m' : ℕ} {p : AbbrevTriEq} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → GroupRing} {f' : X → A → GroupRing} {n : X → A → Bool → ℕ}

private lemma eq_eq6 (h : Exists2 D i p u m f f' n) (x : X) : ExistsFintypeImp3 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine ExistsFintypeImp3.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have h6 : SumIndicEq (fun t : Y × (U → Tri) => absEqSome t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← tri_absEq_mul_prod L g fun c => indic (c = k)]
    simp only [funext_iff, absEqSome]
  rw [tri_absEq_mul_prod, h6.fn73 G]
private lemma exists5 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, ExistsFintypeImp3 D i p U m (f x) (f' x) (n x)) :
    Exists2 D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => indic (c = k)]
  simp only [funext_iff, absEqSome]

lemma mono (h : Exists2 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : Exists2 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, Pred41⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), Pred41⟩
lemma congr (h : Exists2 D i p u m f f' n) {g : X → GroupRing} {g' : X → A' → GroupRing} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, indic (n' x a = k) * g' x a = ∑ a, indic (n x a = k) * f' x a) : Exists2 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma one_one {I : X → Prop} {g : X → Tri → GroupRing} (h : ∀ x, Struct6 D i p (I x) (g x)) :
    Exists2 D i p 1 0 (fun x => indic (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine exists5 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => ExistsSignTypeEq.one_one.f670928, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit Tri) _ _ fun st => ?_
  have count : absEqSome st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [absEqSome, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, SupportedBetween 0 i (f x)) (hn : ∀ x, nrm D (f x) ≤ 2 ^ m) :
    Exists2 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine exists5 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → Tri) : absEqSome st = fun _ => 0 := funext fun c => by simp [absEqSome]
  simp [none, mul_comm]
lemma aux5 {f : J → X → GroupRing} {f' : J → X → A → GroupRing} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, Exists2 D i p u m (f j) (f' j) (n j)) :
    Exists2 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine exists5 (U := J × Fin u) (by simp) fun x => ?_
  convert ExistsFintypeImp3.aux5 fun j => (h j).eq_eq6 x using 2
  funext c
  rw [Finset.sum_apply]
lemma mul_one_mul (h : Exists2 D i p u m f f' n) (M : X' → B → GroupRing) (r : X' → B → X) (he : ∀ x b, SupportedBetween 0 i (M x b))
    (hn : ∀ x, ∑ b, nrm D (M x b) ≤ 2 ^ m') : Exists2 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  exists5 (U := Fin u) (by simp) fun x => ExistsFintypeImp3.mul_one_mul (fun b => h.eq_eq6 (r x b)) (M x) (he x) (hn x)
theorem rw {Struct60 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → GroupRing}
    {f' : Z × T × T → A → GroupRing} {n} (H : Exists2 Struct60.D i p u m f f' n) (hF : Struct60.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + Struct60.s ≤ h') (hp : p.Struct11 h' u σ) :
    FintypeImpGroupRing Struct60 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, indic (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.eq_eq6
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (FintypeImpGroupRing.aux294 (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => indic (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (ExistsSignTypeEq.indic _).f670928.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [indic_eq_zero e, zero_mul, nrm_zero_eq_zero]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [indic_eq_zero e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [indic_eq_zero e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => indic (∀ c, k c ≤ σ)]
    simp only [indic_true_eq_one, one_mul, AbsEqSome, absEqSome]
end Exists2

end
end CoreLib.Counting

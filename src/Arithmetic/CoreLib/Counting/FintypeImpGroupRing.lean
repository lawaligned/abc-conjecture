module

public import Arithmetic.CoreLib.Counting.CutOutInWeight
import Arithmetic.CoreLib.Counting.NrmAbsZeroWordDegLe
import Arithmetic.CoreLib.Counting.EqGtInlEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (Struct60 : Frame) (h i : ℕ) : ℝ := 2 * (2 * (Struct60.D * h) + 1) ^ i

section
variable {Z T α1 α2 : Type} [Fintype Z] [Fintype T]
structure F670928SupportedBetweenZero (D i c : ℕ) (n : ℝ) (L : α1 → α2 → Z → T → T → GroupRing) : Prop where
  f670928 : ∀ xl x2 z x3 tr, SupportedBetween 0 i (L xl x2 z x3 tr)
  norm : ∀ xl x2, ∑ z, ∑ x3, ∑ tr, nrm D (L xl x2 z x3 tr) ≤ 2 ^ c
  left : ExistsFintypeImp2 n fun (p : α1 × T) (q : α2 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : ExistsFintypeImp2 n fun (p : α1 × Z × T) (q : α2 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def sumMulDef (L : α1 → α2 → Z → T → T → GroupRing) (Φ : Z → T → T → GroupRing) (xl : α1) (x2 : α2) : GroupRing :=
  ∑ z, ∑ x3, ∑ tr, L xl x2 z x3 tr * Φ z x3 tr
end

def Eq7 {α1 α2 : Type} [Fintype α2] (s h k : ℕ) (r : ℝ) (A B : α1 → α2 → ℚ) : Prop :=
  ∃ field97 : Matrix α1 α2 ℚ, (field97.rank : ℝ) ≤ r ∧ (∀ x y, |field97 x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, ExistsAbsSub (2 * k / 2 ^ s) (A x y) (B x y + field97 x y)

namespace Eq7
variable {α1 α2 : Type} [Fintype α2] {s h k k' : ℕ} {r r' : ℝ} {A B C : α1 → α2 → ℚ}
lemma mono (H : Eq7 s h k r A B) (e : r ≤ r') : Eq7 s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma aux514 (hr : 0 ≤ r) (H : ∀ x y, ExistsAbsSub (2 * k / 2 ^ s) (A x y) (B x y)) : Eq7 s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma aux409 (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : Eq7 s h k r A B :=
  aux514 hr fun x y => H x y ▸ ExistsAbsSub.aux37 (by positivity) _
lemma congr {A' B' : α1 → α2 → ℚ} (H : Eq7 s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    Eq7 s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : Eq7 s h k r A B) (H' : Eq7 s h k' r' B C) : Eq7 s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast add_rank_le_rank M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).aux103 _)).mono (le_of_eq ?_)
    push_cast
    ring
end Eq7

lemma Frame.zero_le66 (Struct60 : Frame) (h i : ℕ) : 0 ≤ Struct60.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.le283 (Struct60 : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : Struct60.ρ h i ≤ Struct60.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T α1 α2 : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : α1 → α2 → Z → T → T → GroupRing}
  {Φ : Z → T → T → GroupRing}
lemma F670928SupportedBetweenZero.mono (H : F670928SupportedBetweenZero D i c n L) (e : i ≤ i') (e' : c ≤ c') : F670928SupportedBetweenZero D i' c' n L :=
  ⟨fun xl x2 z a b => (H.f670928 xl x2 z a b).mono le_rfl e,
    fun xl x2 => (H.norm xl x2).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma F670928SupportedBetweenZero.zero_le29 (H : F670928SupportedBetweenZero D i c n L) : 0 ≤ n := H.left.zero_le29
private lemma F670928SupportedBetweenZero.zero_le_mul_card (H : F670928SupportedBetweenZero D i c n L) (Struct60 : Frame) (h j k : ℕ) :
    0 ≤ k * Struct60.ρ h j * n * card T / 2 ^ Struct60.Δ := by
  have := H.zero_le29
  have := Struct60.zero_le66 h j
  positivity
lemma F670928SupportedBetweenZero.supportedBetween_zero_sumMul (H : F670928SupportedBetweenZero D i c n L) (e : i ≤ i') (he : ∀ z a b, SupportedBetween 0 i' (Φ z a b)) (xl x2) :
    SupportedBetween 0 i' (sumMulDef L Φ xl x2) :=
  SupportedBetween.aux16 fun z _ => SupportedBetween.aux16 fun a _ => SupportedBetween.aux16 fun b _ => ((H.f670928 xl x2 z a b).mono le_rfl e).mul (he z a b)
private lemma sumMul_eq_sum_one (xl x2) : sumMulDef L Φ xl x2 = ∑ q : Z × T × T, L xl x2 q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [sumMulDef, Fintype.sum_prod_type]
private lemma F670928SupportedBetweenZero.norm' (H : F670928SupportedBetweenZero D i c n L) (xl x2) : ∑ q : Z × T × T, nrm D (L xl x2 q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl x2
lemma F670928SupportedBetweenZero.nrm_sumMul_le_pow (H : F670928SupportedBetweenZero D i c n L) (hn : ∀ z a b, nrm D (Φ z a b) ≤ 2 ^ m) (xl x2) :
    nrm D (sumMulDef L Φ xl x2) ≤ 2 ^ (c + m) := by
  rw [sumMul_eq_sum_one]
  refine (nrm_sum_mem_le _ _).trans ?_
  simpa using sum_nrm_mul_le (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl x2) fun q => by
    simpa using hn _ _ _
private lemma sumMul_eq_gt_sum {Y : Type} [Fintype Y] (M G : Z → T → T → Y → GroupRing) (xl x2) :
    sumMulDef L (fun z a b => ∑ y, M z a b y * G z a b y) xl x2 = ∑ q : (Z × T × T) × Y,
      L xl x2 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [sumMulDef, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma F670928SupportedBetweenZero.sum_nrm_one_mul {Y : Type} [Fintype Y] (H : F670928SupportedBetweenZero D i c n L) {M : Z → T → T → Y → GroupRing}
    (hn : ∀ z a b, ∑ y, nrm D (M z a b y) ≤ 2 ^ m) (xl x2) : ∑ q : (Z × T × T) × Y,
      nrm D (L xl x2 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_nrm_mul_le (L := fun q : Z × T × T => L xl x2 q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl x2) fun q => hn q.1 q.2.1 q.2.2
private lemma F670928SupportedBetweenZero.existsFintype_mul_sumMul {n' : ℝ} (H : F670928SupportedBetweenZero D i c n L) (hl : ExistsFintypeImp2 n' fun a (q : Z × T) => Φ q.1 a q.2) :
    ExistsFintypeImp2 (n * n') (sumMulDef L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).aux16.congr fun xl x2 => by
    simp only [sumMulDef, Fintype.sum_prod_type]
    exact sum_comm
private lemma F670928SupportedBetweenZero.existsFintype_mul_sumMul2 {n' : ℝ} (H : F670928SupportedBetweenZero D i c n L) (hr : ExistsFintypeImp2 n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    ExistsFintypeImp2 (n * n') (sumMulDef L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).aux16.congr fun xl x2 => by simp only [sumMulDef, Fintype.sum_prod_type]
private lemma F670928SupportedBetweenZero.eq_gt_aux_sumMul [Fintype α1] [Fintype α2] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : F670928SupportedBetweenZero D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, SupportedBetween 0 i (Φ z a b)) (hn : ∀ z a b, nrm D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : ExistsFintypeImp2 n' (sumMulDef L Φ)) :
    ((Matrix.of fun x y => aux25 H i (sumMulDef L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |aux25 H i (sumMulDef L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : nrm D (sumMulDef L Φ x y) ≤ 2 ^ h := (hL.nrm_sumMul_le_pow hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, aux25] using
      eq_gt_sumEq_rank (d := D * h) (LtZeroLt H i) _ hw (hL.supportedBetween_zero_sumMul le_rfl he) fun x y e => le_mul19 hD (hn' x y)
  · exact_mod_cast (abs_aux_abs_le (H := H) hi (hL.supportedBetween_zero_sumMul le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A α1 α2 : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : α1 → α2 → Z' → T' × T → T' × T → GroupRing} {M : Z' → T' → T' → A → GroupRing}
private def eqGtOneMulOne (L : α1 → α2 → Z' → T' × T → T' × T → GroupRing) (M : Z' → T' → T' → A → GroupRing)
    (r : Z' → T' → T' → A → Z) (xl : α1) (x2 : α2) (z : Z) (a b : T) : GroupRing :=
  sumIndicEq (fun q : (Z' × T' × T') × A => L xl x2 q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma sumMul_eq_gt_sum_one_mul_one (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → GroupRing) (xl x2) :
    sumMulDef L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl x2 = sumMulDef (eqGtOneMulOne L M r) Φ xl x2 := by
  rw [sumMul_eq_gt_sum, sum_eq_sum_one, sumMulDef]
  refine Eq.symm ((sum_eq_sum9 _).trans ?_)
  simp only [eqGtOneMulOne, sum_sumIndic_mul_eq]

private lemma F670928SupportedBetweenZero.mul_one_mul (H : F670928SupportedBetweenZero D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, SupportedBetween 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, nrm D (M z a b y) ≤ 2 ^ m) : F670928SupportedBetweenZero D i (c + m) (card T' * n) (eqGtOneMulOne L M r) where
  f670928 xl x2 z a b := supportedBetween_sumIndic (fun _ => (H.f670928 _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl x2 := by
    have := H.sum_nrm_one_mul (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl x2
    rw [sum_eq_sum_one] at this
    rw [sum_eq_sum9]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_nrm_sumIndic_le _ _).trans this
  left := (ExistsFintypeImp2.eq33 fun a' : T' => ExistsFintypeImp2.existsFintype_eq_gt_sum (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).mul17 fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * indic (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [eqGtOneMulOne, sumIndicEq, Fintype.sum_prod_type, mul_comm (indic _), mul_assoc]
    exact sum_comm
  right := (ExistsFintypeImp2.eq33 fun b' : T' => ExistsFintypeImp2.existsFintype_eq_gt_sum (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).mul17 fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * indic (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [eqGtOneMulOne, sumIndicEq, Fintype.sum_prod_type, mul_comm (indic _), mul_assoc]
    exact (sum_eq_sum9 _).symm
end

def FintypeImpGroupRing (Struct60 : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → GroupRing) : Prop :=
  ∀ (α1 α2 : Type) [Fintype α1] [Fintype α2] (n : ℝ) (L : α1 → α2 → Z → T → T → GroupRing), F670928SupportedBetweenZero Struct60.D i c n L →
    Eq7 Struct60.s h k (k * Struct60.ρ h (i + k) * n * card T / 2 ^ Struct60.Δ)
      (fun xl x2 => aux25 Struct60.H i (sumMulDef L Φ xl x2)) fun xl x2 => aux25 Struct60.H (i + k) (sumMulDef L Φ' xl x2)

namespace FintypeImpGroupRing
variable {Struct60 : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' f3 : Z → T → T → GroupRing}
lemma aux37 (Φ : Z → T → T → GroupRing) : FintypeImpGroupRing Struct60 h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .aux409 (hL.zero_le_mul_card ..) fun _ _ => rfl
lemma mono (H : FintypeImpGroupRing Struct60 h i k c Φ Φ') (e : c' ≤ c) : FintypeImpGroupRing Struct60 h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ x4} (H : FintypeImpGroupRing Struct60 h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, x4 z a b = Φ' z a b) :
    FintypeImpGroupRing Struct60 h i k c Ψ x4 := by
  rwa [show Ψ = Φ from funext₃ e, show x4 = Φ' from funext₃ e']
lemma trans (H : FintypeImpGroupRing Struct60 h i k c Φ Φ') (H' : FintypeImpGroupRing Struct60 h (i + k) k' c Φ' f3) : FintypeImpGroupRing Struct60 h i (k + k') c Φ f3 := by
  intro α1 α2 _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.zero_le29
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact Struct60.le283 h (Nat.le_add_right ..)
lemma aux32 {h'} (hF : Struct60.Flat i (i + k) h') (he : ∀ z a b, SupportedBetween 0 i (Φ z a b)) : FintypeImpGroupRing Struct60 h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .aux409 (hL.zero_le_mul_card ..) fun xl x2 => (aux_add_eq_aux3 hF (hL.supportedBetween_zero_sumMul le_rfl he xl x2)).symm
lemma fintypeImp_struct_one {m h'} (hF : Struct60.Flat i (i + 1) h') (hE : ∀ z a b, ImpAddSingle i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, SupportedBetween 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, nrm Struct60.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + Struct60.s ≤ h') :
    FintypeImpGroupRing Struct60 h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .aux514 (hL.zero_le_mul_card ..) fun xl x2 => ?_
  have e : aux25 Struct60.H i (sumMulDef L Φ xl x2) = aux25 Struct60.H i (sumMulDef L Φ' xl x2) := by
    have := (ImpAddSingle.aux16 (s := univ) fun z _ => ImpAddSingle.aux16 (s := univ) fun a _ => ImpAddSingle.aux16 (s := univ) fun b _ =>
      (ImpAddSingle.aux37 (L xl x2 z a b)).mul (hE z a b)).aux25 (H := Struct60.H) 1
    simpa only [one_mul, sumMulDef] using this.symm
  rw [e]
  refine (trunc (s := Struct60.s) (hL.supportedBetween_zero_sumMul i.le_succ he xl x2) (hL.nrm_sumMul_le_pow hn xl x2) ?_).mono ?_
  · exact hc.trans (hF.field147 le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma aux294 {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : AbbrevTriEq} (hF : Struct60.Flat i (i + 1) h')
    (L : Z → T → T → Y → GroupRing) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → Tri → GroupRing)
    (hL : ∀ z a b y, SupportedBetween 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, nrm Struct60.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, Struct6 Struct60.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + Struct60.s ≤ h') (hp : p.Struct11 h' u σ) :
    FintypeImpGroupRing Struct60 h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, indic (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → Tri, indic (AbsEqSome σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .aux514 (hL'.zero_le_mul_card ..) fun xl x2 => ?_
  obtain ⟨h1, h2, h3⟩ := hF.field147 le_rfl i.lt_succ_self
  rw [sumMul_eq_gt_sum, sumMul_eq_gt_sum, Nat.cast_one, mul_one]
  exact existsAbs_div_pow_aux _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.f670928 _ _ _ _ _).mul (hL _ _ _ _)) (hL'.sum_nrm_one_mul hn xl x2) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {arg31 arg78 : Z → T → T → GroupRing} (hF : Struct60.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + arg31 z a b + arg78 z a b)
    (he : ∀ z a b, SupportedBetween 0 i (Φ' z a b) ∧ SupportedBetween 0 i (arg31 z a b) ∧ SupportedBetween 0 i (arg78 z a b))
    (hn : ∀ z a b, nrm Struct60.D (arg31 z a b) ≤ 2 ^ m ∧ nrm Struct60.D (arg78 z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : ExistsFintypeImp2 (card T / 2 ^ Struct60.Δ) fun a (q : Z × T) => arg31 q.1 a q.2)
    (hr : ExistsFintypeImp2 (card T / 2 ^ Struct60.Δ) fun (q : Z × T) b => arg78 q.1 q.2 b) : FintypeImpGroupRing Struct60 h i 1 c Φ Φ' := by
  intro α1 α2 _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.eq_gt_aux_sumMul (H := Struct60.H) Struct60.zeroLt10 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.existsFintype_mul_sumMul hl)
  obtain ⟨r2, a2⟩ := hL.eq_gt_aux_sumMul (H := Struct60.H) Struct60.zeroLt10 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.existsFintype_mul_sumMul2 hr)
  refine ⟨(.of fun x y => aux25 Struct60.H i (sumMulDef L arg31 x y)) + .of fun x y => aux25 Struct60.H i (sumMulDef L arg78 x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (add_rank_le_rank _ _)).trans ?_
    have := hL.zero_le29
    calc _ ≤ Struct60.ρ h i * n * card T / 2 ^ Struct60.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact Struct60.le283 h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : sumMulDef L Φ x y = sumMulDef L Φ' x y + (sumMulDef L arg31 x y + sumMulDef L arg78 x y) := by
      simp only [sumMulDef, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [aux_add_eq_aux3 hF (hL.supportedBetween_zero_sumMul le_rfl (fun z a b => (he z a b).1) x y), split, aux25, sumEq_add_eq_sumEq_add_sumEq, sumEq_add_eq_sumEq_add_sumEq]
    exact ExistsAbsSub.aux37 (by positivity) _
lemma mul_one_mul {A : Type} [Fintype A] {m : ℕ} (H : FintypeImpGroupRing Struct60 h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → GroupRing)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, SupportedBetween 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, nrm Struct60.D (M z a b y) ≤ 2 ^ m) :
    FintypeImpGroupRing Struct60 h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro α1 α2 _ _ n L hL
  refine ((H _ _ _ _ (hL.mul_one_mul r he hn)).congr (fun xl x2 => ?_) fun xl x2 => ?_).mono (le_of_eq ?_)
  · rw [sumMul_eq_gt_sum_one_mul_one]
  · rw [sumMul_eq_gt_sum_one_mul_one]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma fintypeImp_struct_eq_gt_eq_gt (H : FintypeImpGroupRing Struct60 h i k c Φ Φ') (e : T' ≃ T) :
    FintypeImpGroupRing Struct60 h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro α1 α2 _ _ n L hL
  have hp (Ψ : Z → T → T → GroupRing) xl x2 : sumMulDef L (fun z a b => Ψ z (e a) (e b)) xl x2 =
      sumMulDef (fun xl x2 z a b => L xl x2 z (e.symm a) (e.symm b)) Ψ xl x2 := by
    simp only [sumMulDef, ← e.sum_comp, e.symm_apply_apply]
  have hL' : F670928SupportedBetweenZero Struct60.D i c n fun xl x2 z a b => L xl x2 z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.f670928 _ _ _ _ _, fun xl x2 => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl x2,
    hL.left.comp (fun p : α1 × T => (p.1, e.symm p.2)) fun q : α2 × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : α1 × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : α2 × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl x2 => by rw [hp]) fun xl x2 => by rw [hp]
end FintypeImpGroupRing

def fn215 {Γ boolCubeImpFinAdd O T α1 α2 : Type} [Fintype Γ] [Fintype boolCubeImpFinAdd] {B : ℕ} (e : Fin B → (boolCubeImpFinAdd ≃ O × T))
    (Ll : Γ → α1 → boolCubeImpFinAdd → GroupRing) (Lr : Γ → α2 → boolCubeImpFinAdd → GroupRing) (finBoolFin : Fin B → Γ × O × O → T → T → GroupRing) (xl : α1) (x2 : α2) : GroupRing :=
  ∑ γ, ∑ sg : Fin (B + 1) → boolCubeImpFinAdd, Ll γ xl (sg 0) * Lr γ x2 (sg (.last B)) *
    ∏ c, finBoolFin c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ boolCubeImpFinAdd O T α1 α2 : Type} [Fintype Γ] [Fintype boolCubeImpFinAdd] [Fintype O] [Fintype T]
private def fn237 (e : boolCubeImpFinAdd ≃ O × T) (C : Γ × O × O → T → T → GroupRing) (γ : Γ) (s s' : boolCubeImpFinAdd) : GroupRing :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def oneSymmOne (e : boolCubeImpFinAdd ≃ O × T) (Ll : Γ → α1 → boolCubeImpFinAdd → GroupRing) (R : Γ → α2 → boolCubeImpFinAdd → GroupRing) (xl : α1) (x2 : α2)
    (z : Γ × O × O) (a b : T) : GroupRing := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 x2 (e.symm (z.2.2, b))

private lemma sum_one_symm_one {K : Type} [AddCommMonoid K] (e : boolCubeImpFinAdd ≃ O × T) (G : Γ → boolCubeImpFinAdd → boolCubeImpFinAdd → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma sumMul_oneSymm_eq_sum (e : boolCubeImpFinAdd ≃ O × T) (Ll : Γ → α1 → boolCubeImpFinAdd → GroupRing) (R : Γ → α2 → boolCubeImpFinAdd → GroupRing)
    (C : Γ × O × O → T → T → GroupRing) (xl x2) :
    sumMulDef (oneSymmOne e Ll R) C xl x2 = ∑ γ, ∑ s', (∑ s, Ll γ xl s * fn237 e C γ s s') * R γ x2 s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sum_one_symm_one e]
  simp only [sumMulDef, oneSymmOne, fn237, e.apply_symm_apply, mul_right_comm]

private lemma fSupported_add_card_oneSymm {D i g a b : ℕ} (e : boolCubeImpFinAdd ≃ O × T) {Ll : Γ → α1 → boolCubeImpFinAdd → GroupRing} {R : Γ → α2 → boolCubeImpFinAdd → GroupRing}
    (e1 : ∀ γ x s, SupportedBetween 0 i (Ll γ x s)) (e2 : ∀ γ x s, SupportedBetween 0 i (R γ x s)) (n1 : ∀ γ x s, nrm D (Ll γ x s) ≤ 2 ^ a)
    (h6 : ∀ γ x s, nrm D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card boolCubeImpFinAdd ≤ 2 ^ g) :
    F670928SupportedBetweenZero D i (g + g + g + (a + b)) (card (Γ × O)) (oneSymmOne e Ll R) where
  f670928 _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl x2 := by
    refine (sum_one_symm_one e fun γ s s' => nrm D (Ll γ xl s * R γ x2 s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sum_nrm_le_pow ?_ fun q => nrm_mul_le_pow_add (n1 _ _ _) (h6 _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := ExistsFintypeImp2.index (fun (j : Γ × O) (p : α1 × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : α2 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (ExistsFintypeImp2.index (fun (j : Γ × O) (q : α2 × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : α1 × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma mul_add_mul_card_mul_card_boolCube {Struct60 : Frame} [Fintype α1] [Fintype α2] {B h i k c l m g : ℕ} (e : Fin B → (boolCubeImpFinAdd ≃ O × T))
    (Ll : Γ → α1 → boolCubeImpFinAdd → GroupRing) (Lr : Γ → α2 → boolCubeImpFinAdd → GroupRing) (finBoolFin f4 : Fin B → Γ × O × O → T → T → GroupRing)
    (H : ∀ j, FintypeImpGroupRing Struct60 h (i + j.1 * k) k c (finBoolFin j) (f4 j))
    (e1 : ∀ γ x s, SupportedBetween 0 i (Ll γ x s)) (e2 : ∀ γ x s, SupportedBetween 0 i (Lr γ x s)) (h8 : ∀ j z a b, SupportedBetween 0 i (finBoolFin j z a b))
    (h9 : ∀ j z a b, SupportedBetween 0 (i + (j.1 + 1) * k) (f4 j z a b))
    (n1 : ∀ γ x s, nrm Struct60.D (Ll γ x s) ≤ 2 ^ l) (h6 : ∀ γ x s, nrm Struct60.D (Lr γ x s) ≤ 2 ^ m)
    (zeroDefGe : ∀ j z a b, nrm Struct60.D (finBoolFin j z a b) ≤ 2 ^ m) (h10 : ∀ j z a b, nrm Struct60.D (f4 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card boolCubeImpFinAdd ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    Eq7 Struct60.s h (B * k) (B * k * Struct60.ρ h (i + B * k) * card Γ * card boolCubeImpFinAdd / 2 ^ Struct60.Δ)
      (fun xl x2 => aux25 Struct60.H i (∑ γ, ∑ s, Ll γ xl s * absZeroEq27 (fun j => fn237 (e j) (finBoolFin j) γ) (Lr γ x2) s))
      fun xl x2 => aux25 Struct60.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * absZeroEq27 (fun j => fn237 (e j) (f4 j) γ) (Lr γ x2) s) := by
  induction B generalizing i l Ll with
  | zero => exact .aux409 (by simp) fun xl x2 => by simp [absZeroEq27]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((fSupported_add_card_oneSymm (e 0)
      (R := fun γ x2 => absZeroEq27 (fun j : Fin B => fn237 (e j.succ) (finBoolFin j.succ) γ) (Lr γ x2)) e1
      (fun γ x s => supportedBetween_absZero_wordDeg (fun _ _ _ => h8 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => nrm_absZero_wordDeg_le hS (fun _ _ _ => zeroDefGe _ _ _ _) (h6 γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have Pred41 := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * fn237 (e 0) (f4 0) γ s s') (fun j => finBoolFin j.succ) (fun j => f4 j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => SupportedBetween.aux16 fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((h9 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (h8 _ z a b).mono le_rfl hk)
      (fun j z a b => (h9 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (nrm_sum_mem_le _ _).trans
        (sum_nrm_le_pow hS fun s => nrm_mul_le_pow_add (n1 _ _ _) (h10 0 _ _ _)))
      (fun j => zeroDefGe j.succ) (fun j => h10 j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [sumMul_oneSymm_eq_sum, Fin.val_zero, zero_mul, add_zero] at first
    simp only [sum_mul_absZero_wordDeg]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans Pred41).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := Struct60.le283 h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * Struct60.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ Struct60.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem mul_add_mul_card {Struct60 : Frame} {Γ boolCubeImpFinAdd O T α1 α2 : Type} [Fintype Γ] [Fintype boolCubeImpFinAdd] [Fintype O] [Fintype T] [Fintype α1]
    [Fintype α2] {B h i k c m g : ℕ} (e : Fin B → (boolCubeImpFinAdd ≃ O × T)) (Ll : Γ → α1 → boolCubeImpFinAdd → GroupRing) (Lr : Γ → α2 → boolCubeImpFinAdd → GroupRing)
    (finBoolFin f4 : Fin B → Γ × O × O → T → T → GroupRing) (H : ∀ j, FintypeImpGroupRing Struct60 h (i + j.1 * k) k c (finBoolFin j) (f4 j))
    (e1 : ∀ γ x s, SupportedBetween 0 i (Ll γ x s)) (e2 : ∀ γ x s, SupportedBetween 0 i (Lr γ x s)) (h8 : ∀ j z a b, SupportedBetween 0 i (finBoolFin j z a b))
    (h9 : ∀ j z a b, SupportedBetween 0 (i + (j.1 + 1) * k) (f4 j z a b))
    (n1 : ∀ γ x s, nrm Struct60.D (Ll γ x s) ≤ 2 ^ m) (h6 : ∀ γ x s, nrm Struct60.D (Lr γ x s) ≤ 2 ^ m)
    (zeroDefGe : ∀ j z a b, nrm Struct60.D (finBoolFin j z a b) ≤ 2 ^ m) (h10 : ∀ j z a b, nrm Struct60.D (f4 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card boolCubeImpFinAdd ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    Eq7 Struct60.s h (B * k) (B * k * Struct60.ρ h (i + B * k) * card Γ * card boolCubeImpFinAdd / 2 ^ Struct60.Δ)
      (fun xl x2 => aux25 Struct60.H i (fn215 e Ll Lr finBoolFin xl x2))
      fun xl x2 => aux25 Struct60.H (i + B * k) (fn215 e Ll Lr f4 xl x2) := by
  have hl (C : Fin B → Γ × O × O → T → T → GroupRing) xl x2 : fn215 e Ll Lr C xl x2 =
      ∑ γ, ∑ s, Ll γ xl s * absZeroEq27 (fun j => fn237 (e j) (C j) γ) (Lr γ x2) s :=
    sum_congr rfl fun γ _ => zero_mul_last_mul (Ll γ xl) (fun j => fn237 (e j) (C j) γ) (Lr γ x2)
  simp only [hl]
  exact mul_add_mul_card_mul_card_boolCube e Ll Lr finBoolFin f4 H e1 e2 h8 h9 n1 h6 zeroDefGe h10 hΓ hS (by rw [add_mul] at hc; omega)

def abs3 {R : Type} [Fintype R] (fn225 : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | fn225 r = some j ∧ κ r = 1}

structure FrameDefFintype where
  Struct60 : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def EqSomeImpLeOne (p : FrameDefFintype) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → GroupRing) (fn225 : R → Option (ℕ × Bool))
    (V : (R → F) → X → GroupRing) : Prop :=
  (∀ r j, fn225 r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → GroupRing, (∀ x, SupportedBetween 0 p.i₀ (L x)) →
    ∑ x, nrm p.Struct60.D (L x) ≤ 2 ^ p.c →
    ExistsAbsSub (2 * k / 2 ^ p.Struct60.s) (aux25 p.Struct60.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (aux25 p.Struct60.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, indic (∀ j, ∑ q, abs3 fn225 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace EqSomeImpLeOne
variable {p : FrameDefFintype} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → GroupRing}
  {fn225 : R → Option (ℕ × Bool)} {V : (R → F) → X → GroupRing}
lemma aux37 (f : X → GroupRing) : EqSomeImpLeOne p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, indic (∀ j, ∑ q, abs3 nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, indic_eq_one (by simp [abs3]),
      one_mul]
  simp only [e]
  exact ExistsAbsSub.aux37 (by simp) _
lemma aux32 (H : EqSomeImpLeOne p k f fn225 V) (hF : p.Struct60.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, SupportedBetween 0 (p.i₀ + k) (V κ x)) :
    EqSomeImpLeOne p (k + 1) f fn225 V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.field147 (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, aux_add_one_eq_aux h1 (SupportedBetween.aux16 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (SupportedBetween.aux16 fun κ _ => (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma abs_elim_eq_gt {U B : Type} [Fintype U] [Fintype B] (fn225 : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    abs3 (Sum.elim fn225 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      abs3 fn225 (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [abs3, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma sum_abs_elim_eq {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, fn225 r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, abs3 (Sum.elim fn225 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, abs3 fn225 (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have eq23 q c : abs3 fn225 (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [abs_elim_eq_gt, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [eq23] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, eq23] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem aux29 (H : EqSomeImpLeOne p k f fn225 V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : AbbrevTriEq}
    (hF : p.Struct60.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → GroupRing) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → Tri → GroupRing) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → GroupRing)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, indic (I κ x a u))
    (hM : ∀ κ x a, SupportedBetween 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, nrm p.Struct60.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, Struct6 p.Struct60.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, indic (∀ c, b (.inl c) = indic (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.Struct60.s ≤ p.h) (ht : t.Struct11 p.h (p.Q * u) p.σ) :
    EqSomeImpLeOne p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim fn225 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.field147 (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : GroupRing :=
    indic (∀ j, ∑ q, abs3 fn225 (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, nrm p.Struct60.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (sum_imp_prod_nrm hQ fun q => hn (x q))
    exact nrm_mul_le_nrm.trans ((mul_le_of_le_one_left (zero_le_nrm _ _) (nrm_indic_le_one _)).trans (nrm_prod_mem_le _ _))
  have card_le_card_add := existsAbs_div_pow_aux (H := p.Struct60.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sum_nrm_mul_le (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (ExistsAbsSub.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.Struct60.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert card_le_card_add using 2
  · simp only [hV, N, ← sum_prod_eq_prod, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := indic_abs_inl_eq p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, sum_abs_elim_eq fun r j e => (H.1 r j e).2]
    refine (eq_gt_inl_eq fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      indic ((∀ j, ∑ q, abs3 fn225 (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum_prod_eq_prod, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← indic_mul_indic_eq_indic_and]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : EqSomeImpLeOne p k f fn225 V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → GroupRing) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, SupportedBetween 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, nrm p.Struct60.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    FintypeImpGroupRing p.Struct60 h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, indic (∀ j, ∑ q, abs3 fn225 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .aux514 (hL.zero_le_mul_card ..) fun xl x2 => ?_
  have := H.2 Q hQ (sumIndicEq (fun q : (Z × T × T) × Y => L xl x2 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (supportedBetween_sumIndic (fun _ => (hL.f670928 _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_nrm_sumIndic_le _ _).trans ((hL.sum_nrm_one_mul hn xl x2).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_sumIndic_mul_eq, sum_sumIndic_mul_eq] at this
  rwa [sumMul_eq_gt_sum, sumMul_eq_gt_sum]
end EqSomeImpLeOne

end
end CoreLib.Counting

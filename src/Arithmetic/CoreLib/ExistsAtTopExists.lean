module

public import Arithmetic.CoreLib.SubMulLogCard
public import Arithmetic.CoreLib.ZeroSubZeroFalseZero
import Arithmetic.CoreLib.NSAux.MulAddMulLog
import Arithmetic.CoreLib.NSAux.AddMulCardMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def ImpZeroImp.ExistsAtTopExists {P : Type} (F : ImpZeroImp P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * powerOf l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (defSumLogStruct D y) ≤ s * l

private theorem powerOf_eq_fin_imp (Q : Type) [DecidableEq Q] (l : ℕ) : powerOf l (fn91 Q) = fn91 (Fin l → Q) := by
  funext z
  simp only [powerOf, fn91, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem mul_sub_mul_log (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.StructMemEqDef → ∀ s : ℝ,
      F.Eq7 (fn91 Q) zeroSubAdd (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := sub_mul_log_card K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, x2⟩ := F.struct_of_exists_flat2 (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : Plane => !₂[0, -3] + (8 : ℝ) • p) ∘ singleOneSub = zeroSubAdd := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [singleOneSub, zeroSubAdd, hi, hl]
  have h8 := hG (defSumLogStruct D singleOneSub)
  rw [ImpZeroImp.pullback_defSum_eq_defSum, hpos] at h8
  have := hq₀ Q hQ G (x2 _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem fin_imp_comp_one (F : Flat) (pos : Λ → Plane) (e : NS3 → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (tendstoAtTop : (J : ℝ) ≤ Real.exp (η * l))
    (h : ExistsFinImpSignTypeFin (1 / 2) acc J (powerOf l (push e (fn91 Q))) (powerOf l (tensorProd x b)))
    (ha : ∀ θ, F.Eq7 (powerOf l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.Eq7 (fn91 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (defSumLogStruct b pos) + F.g pos * η) * l) := by
  have hcard := NSAux26.card_fin_imp_le hX hY l
  have h8 : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | x2
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 x2)).2 tendstoAtTop
  have h9 : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := ImpZeroImp.Eq7.add_mul_card_mul h fun θ => (ha θ).powerOf_tensorProd_powerOf hb hb'
  have h2 := h1.aux36 (S := push e (fn91 (Fin l → Q))) (fun _ w i fn203 => w fn203 i) fun z => by
    rw [← powerOf_eq_fin_imp]
    rfl
  refine (h2.comp2 e fun _ _ => Classical.arbitrary Q).mono ?_ (h9 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (h9 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left h8 (F.zero_le8 pos)]

theorem Flat.subst (F : Flat) (hF : F.StructMemEqDef) (pos : Λ → Plane) (e : NS3 → Λ) (he : ∀ l, pos (e l) = zeroSubAdd l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : ZeroLtImpExistsMem MemSetImp.memEqUniv (push e (fn91 Q)) (tensorProd x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.ExistsAtTopExists x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (defSumLogStruct b pos) := by
  have h8 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have h9 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos h8
  have hg := F.zero_le8 pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (defSumLogStruct b pos) + F.g pos * η := fun η hη x2 => by
    obtain ⟨q₀, hq₀⟩ := mul_sub_mul_log (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, h10, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, tendstoAtTop, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have h11 : (2 : ℝ) ≤ l := by exact_mod_cast h10
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have h6 := fin_imp_comp_one F pos e hb hX hY hb' hη.le tendstoAtTop hrel hl
    rw [show pos ∘ e = zeroSubAdd from funext he] at h6
    have h14 := hq₀ (Fin l → Q) ?_ F hF _ (h6.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at h14
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have h15 : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [h15 (-(7 * B + 1)) (by linarith), h15 (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ h9, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem le_mul15 (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.ExistsAtTopExistsImpFin.existsAt_max_zero_add {F : Flat} {x : Struct33 Plane} {S : Finset ℕ} {s H c : ℝ}
    (h : F.ExistsAtTopExistsImpFin x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.ExistsAtTopExists x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((le_mul15 (Real.log #S) hε).and
    (le_mul15 (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, x2⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := ImpZeroImp.Eq7.mul_add_mul_log (F := F.toImpZeroImp) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' x3 => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') x3) (hx.powerOf m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using x2 z

theorem ImpZeroImp.ExistsAtTopExists.fn40 {P : Type} {F : ImpZeroImp P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.ExistsAtTopExists x y s H c) (A : ∀ v, Finset (X v)) :
    F.ExistsAtTopExists (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => ImpZeroImp.Eq7.aux36 (hl θ) (fun _ w i => w i) fun _ => rfl

theorem ImpZeroImp.ExistsAtTopExists.move {P : Type} {F : ImpZeroImp P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.ExistsAtTopExists x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.ExistsAtTopExists x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (ImpZeroImp.Eq7.move (hl θ) (NSAux26.sum_log_card_fin hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem ImpZeroImp.ExistsAtTopExists.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : ImpZeroImp P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.ExistsAtTopExists x (y ∘ f) s H c) :
    F.ExistsAtTopExists (CoreLib.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => ImpZeroImp.Eq7.aux40 f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem ImpZeroImp.ExistsAtTopExists.powerOf {P : Type} {F : ImpZeroImp P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.ExistsAtTopExists x y s H c) {ϱ : ℕ} (h8 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.ExistsAtTopExists (CoreLib.powerOf ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := NSAux26.zero_le_and_abs x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (defSumLogStruct x y)) with hK
  obtain ⟨L₀, x2⟩ := eventually_atTop.1 (le_mul15 K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, h6⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, h9⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m h8
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro h9)) h8
  have x3 := x2 l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast h9)
  have hF := F.zero_le29 (defSumLogStruct x y)
  have h10 : r * (|s| + |H| + |c| + A + F.val (defSumLogStruct x y)) ≤ K := by
    rw [hK]
    gcongr
  have h11 : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (defSumLogStruct x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (h10.trans x3)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (ImpZeroImp.Eq7.aux24 (h6 θ) hx hxA h9).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h11 (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h11 (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [h11 (-s + F.val (defSumLogStruct x y)) (by linarith [neg_le_abs s])]

end CoreLib

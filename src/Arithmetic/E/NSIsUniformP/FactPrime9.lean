import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.BigSumUnivEqGtOmit

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero17

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ}

def fn150 {N : ℕ} (E : Omega → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : Omega → T → ZMod N :=
  fun ω b => E ω b

theorem indep5 {N : ℕ} [NeZero N] {Δ : Type} {E : Omega → Fin (n + 1) → ZMod N} {Z : Omega → Δ} (hE : IsUniform E)
    (h6 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (paired (fn150 E T) Z) :=
  indep6 (IsUniform.indep_eq_gt (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (h6.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem isUniform_eqCast {N : ℕ} [NeZero N] {E : Omega → Fin (n + 1) → ZMod N} (hE : IsUniform E) (i : Fin n) (v : ℤ) :
    IsUniform (eqCastSuccAdd E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (cardDiv2 f hf)

variable {l : ℝ≥0} {η : ℝ} {D : ImpGeZeroImpOmega W}

theorem aux492 (L : Zero4 D η l) (elimEqGtInlInr : ModP.Struct39 p η l) {j : ℕ} (hj : j ≤ n) {E : Omega → ZMod (p ^ n)}
    (hE : IsUniform E) : InPolar (toNNRealDefAddMul η l • (L.G j).up n E) ∧ DependsOnRV E (toNNRealDefAddMul η l • (L.G j).up n E) :=
  have h := ((L.good j).bigSum_eq_gt_lt elimEqGtInlInr hj).1
  ⟨(h.inPolar E hE).smul _, dependsOnRV_smul2 (h.eqv.dependsOnRV hE) _⟩

theorem eqGt_eq_gt_bigSum (f3 : FactPrimeNeZero15) (f4 : FactPrimeNeZero6) (L : Zero4 D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : Omega → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : Omega → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (tendstoAtTop : ∀ a, J a = toNNRealDefAddMul η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (elimEqGtInlInr : ModP.Struct39 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : IsUniform E) (h6 : Indep E Z) (hy : ∀ v, DependsOnRV Z (y v))
    (T : Finset (Fin n)) : eqGt5 p c (fun v => bigSum T J ⊞₂ y v) 0 = (k : ℝ≥0) • bigSum T J ⊞₂ eqGt5 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), IsUniform fun ω => E ω b := fun b => IsUniform.one_one (E := fun α ω => E ω α) hE b
  have h8 : ∀ a, InPolar (J a) ∧ DependsOnRV (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [tendstoAtTop]; exact aux492 L elimEqGtInlInr (Nat.sub_le n a) (hunif _)
  have hind : LocAndPrOf fun a (ω : Omega) => E ω (Fin.castSucc a) :=
    (isUniform_eq_gt_iff.1 (IsUniform.aux2 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [bigSum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (paired (fn150 E (T.image Fin.castSucc)) Z) :=
      indep5 hE h6 (by simpa [Fin.castSucc_inj] using ha)
    have hT : DependsOnRV (paired (fn150 E (T.image Fin.castSucc)) Z) (bigSum T J) := (zeroZero_abs_dependsOnRV_and _).1.bigSum fun b hb =>
      (h8 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, DependsOnRV (paired (fn150 E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : DependsOnRV (paired (fn150 E (T.image Fin.castSucc)) Z) (eqGt5 p c y 0) := dependsOnRV_eqGt hc' hy' 0
    rw [f3 hind (fun b => h8 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (dist_eq_dist_and_eq hi (h8 a).1 (h8 a).2 hT (hy' v)).2.symm]
    rw [tendstoAtTop a, f4 L elimEqGtInlInr (Nat.sub_le n a) hc (hunif _) hi (fun v => dependsOnRV2 hT (hy' v)) _ 0, ih, smul_eq_smul,
      mul_smul, ← tendstoAtTop a]
    exact (dist_eq_dist_and_eq hi ((h8 a).1.smul k) (dependsOnRV_smul2 (h8 a).2 k) (dependsOnRV_smul2 hT k) hH).2

end FactPrimeNeZero17

open FactPrimeNeZero17 in
theorem factPrime71 (f3 : FactPrimeNeZero15) (f4 : FactPrimeNeZero6) (f5 : FactPrimeNeZero7) : FactPrimeNeZero17 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i elimEqGtInlInr ht hη hk hlk hc hE h6 hy
  have hunif : ∀ b : Fin (n + 1), IsUniform fun ω => E ω b := fun b => IsUniform.one_one (E := fun α ω => E ω α) hE b
  have x2 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (paired (fun ω => E ω i.succ) (paired (fn150 E (O.image Fin.castSucc)) Z)) :=
    (indep5 hE h6 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (paired (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (paired (fn150 E (O.image Fin.castSucc)) Z) := (h₁₂.eq520 (indep5 hE h6 hsucc)).1
  have h9 : IsUniform (paired (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    isUniform_paired_iff_isUniform.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = toNNRealDefAddMul η l • (L.G (n - (i + 1) + 1)).up n
      (addMul (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        toNNRealDefAddMul η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, tendstoAtTop⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = toNNRealDefAddMul η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h8 : ∀ a, InPolar (J a) ∧ DependsOnRV (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [tendstoAtTop]; exact aux492 L elimEqGtInlInr (Nat.sub_le n a) (hunif _)
  have d4 : DependsOnRV (paired (fn150 E (O.image Fin.castSucc)) Z) (bigSum O J) := (zeroZero_abs_dependsOnRV_and _).1.bigSum fun b hb =>
    (h8 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => eqCastSuccAdd E i v ω i) = addMul (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [eqCastSuccAdd, addMul]
  have h10 : ∀ v, DependsOnRV (paired (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((isUniform_eq_gt_iff (E := fun a ω => eqCastSuccAdd E i v ω a)).1 (isUniform_eqCast hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine dependsOnRV2 ((aux492 L elimEqGtInlInr (by omega) hS).2.mono fun ω ω' e => ?_)
      ((aux492 L elimEqGtInlInr (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [addMul, paired, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, InPolar (x v) ∧ eqGt11 L n (eqCastSuccAdd E i v) = x v ⊞₂ bigSum O J := fun v => by
    obtain ⟨hS, h11⟩ := (isUniform_eq_gt_iff (E := fun a ω => eqCastSuccAdd E i v ω a)).1 (isUniform_eqCast hE i v)
    obtain ⟨x3, h14⟩ : ∃ x3 : Fin n → W.M.F, x3 = fun a : Fin n => toNNRealDefAddMul η l • (L.G (n - a)).up n fun ω => eqCastSuccAdd E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, InPolar (x3 a) ∧ DependsOnRV (fun ω => eqCastSuccAdd E i v ω a) (x3 a) := fun a => by
      rw [h14]; exact aux492 L elimEqGtInlInr (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, x4, hmem, hN⟩ := zeroMem_and_mem_and_mem_inPolar h11 hm
    have h15 : eqGt11 L n (eqCastSuccAdd E i v) = bigSum Finset.univ x3 := by rw [h14]; rfl
    have hon : x3 i = toNNRealDefAddMul η l • (L.G (n - (i + 1) + 1)).up n
        (addMul (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [h14]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have h16 : bigSum O x3 = bigSum O J := by
      simp only [bigSum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [h14, tendstoAtTop]
      simp [eqCastSuccAdd, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [h15, f3 h11 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h17 : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have h18 : x3 ⟨i + 1, h⟩ = toNNRealDefAddMul η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [h14]
        simp only [eqCastSuccAdd, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = x3 i ⊞₂ x3 ⟨i + 1, h⟩ := by rw [hx, hon, h18]
      refine ⟨hxv ▸ hN _ (x4.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [f3 h11 hm hi', ← ZeroMemSmulGeZero.eq520 x4 (hmem i) (hmem _)
        (ZeroZero.bigSum ⟨x4.zero, x4.smul, x4.box⟩ fun a _ => hmem a), h17, h16, hxv]
    · have h17 : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = x3 i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [OmegaImpZMod.up, MetricCone.smul_zero_eq_zero, zero_eq]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [h17, h16, hxv]⟩
  have h19 : ∀ (v : ℤ) (w : W.M.F), DependsOnRV Z w → eqGt11 L n (eqCastSuccAdd E i v) ⊞₂ w = x v ⊞₂ (bigSum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (dist_eq_dist_and_eq hind (hsplit v).1 (h10 v) d4 (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : DependsOnRV Z (eqGt5 p c y 0) := dependsOnRV_eqGt hc' hy 0
  have h20 : ∀ v, DependsOnRV (paired (fn150 E (O.image Fin.castSucc)) Z) (bigSum O J ⊞₂ y v) := fun v =>
    dependsOnRV2 d4 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h22 := f5 L elimEqGtInlInr (by omega) hk hc h9 hind h20 hx 0
  have h24 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => eqGt11 L n (eqCastSuccAdd E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (bigSum O J ⊞₂ y v) from
      funext fun v => h19 _ _ (hy v), h22.1, eqGt_eq_gt_bigSum f3 f4 L J tendstoAtTop elimEqGtInlInr hc hE h6 hy O,
    h19 0 _ (dependsOnRV_smul2 hH _), smul_eq_smul, smul_eq_smul, smul_smul, inv_mul_cancel₀ h24, one_smul]
  refine (dist_dist2 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ h24, one_smul], distSmulEq,
    NNReal.coe_inv, NNReal.coe_natCast]
  have h25 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h26 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (eqGt5 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [h22.2, upperEnd, lo]
    have h27 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h26 (sq_nonneg _))
          (by linarith [elimEqGtInlInr.ltOneDiv]) (by linarith [elimEqGtInlInr.zeroLt6]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have h28 : dist (eqGt5 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := eqGt5 p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (eqGt5 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left h28 (by positivity)
    _ = 2 / t := by field_simp

end Arithmetic2.E.NSIsUniformP

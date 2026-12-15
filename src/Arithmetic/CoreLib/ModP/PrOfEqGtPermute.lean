module

public import Arithmetic.CoreLib.ModP.IsUniformCoordOf

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSAbsPrOf

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem prOf_eq_gt_ne3 {X : Omega → ZMod q} {V : Omega → ℤ} (hX : IsUniform X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    prOf (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using prOf_eq_gt_le_div_card hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (filter_zMod_eq_gt q (V ω)).trans (hb ω)

theorem prOf_eq_gt_add_eq_mem_ico {X : Omega → ZMod q} {Z : Omega → Δ} (hX : IsUniform X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    prOf (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), prOf fun ω => P (Z ω) a :=
  (prOf_eq_gt_eq_prOf_eq_gt hX hi fun z x => P z (x.val + c)).trans (zMod_add_eq_mem q c fun a => prOf fun ω => P (Z ω) a)

theorem prOf_eq_gt_add {E : Omega → ZMod m} {K : Omega → ZMod k} {Z : Omega → Δ} (hE : IsUniform (paired E K)) (hi : Indep (paired E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : prOf (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), prOf fun ω => P (Z ω) a :=
  (prOf_eq_gt_eq_prOf_eq_gt hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (zMod_one_add_mul m k c fun a => prOf fun ω => P (Z ω) a)

theorem aux457 (hk : q / m = k) {X : Omega → ZMod q} {Z : Omega → Δ} (hX : IsUniform X) (hi : Indep X Z) :
    ∃ (E : Omega → ZMod m) (K : Omega → ZMod k), IsUniform (paired E K) ∧ Indep (paired E K) Z ∧
      prOf (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, x2⟩ := isUniform_and_indep_of_exists_omega (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := permute_eq_and_prOf (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := prOf_eq_gt_add_eq_mem_ico hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := prOf_eq_gt_add (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW x2 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((aux155 (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => zero_le_prOf2 _) fun _ => prOf_le_one2 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (permute g W ω).1, fun ω => (permute g W ω).2, hW.permute g, hg ▸ x2.permute g, ?_⟩
  exact (prOf_eq_prOf2 fun _ => ne_comm).trans_le hτ

theorem aux180 (hm : m ≤ q) {X : Omega → ZMod q} {Z : Omega → Δ} (hX : IsUniform X) (hi : Indep X Z) :
    ∃ E : Omega → ZMod m, IsUniform E ∧ Indep E Z ∧ prOf (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, x2, hτ⟩ := aux457 (m := m) rfl hX hi
  refine ⟨E, (isUniform_paired_iff_isUniform.1 hE).1, indep7 x2 fun _ _ e => congrArg Prod.fst e,
    prOf_eq_gt_not_le hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem isUniform_paired_and_isUniform {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : Omega → ZMod q} {Y : Omega → ZMod r}
    (h : IsUniform (paired X Y)) : ∃ (E : Omega → ZMod Q) (Y' : Omega → ZMod r) (K : Omega → ZMod k),
      IsUniform (paired E Y') ∧ IsUniform K ∧ Indep K (paired E Y') ∧
      prOf (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      prOf (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨E, K, x2, h6, hτ⟩ := aux457 hk hX hi
  obtain ⟨hE, hK, x3⟩ := isUniform_paired_iff_isUniform.1 x2
  obtain ⟨hY', x4⟩ := h6.symm.eq_gt hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := prOf_eq_gt_ne3 (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (indep4 h6.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    isUniform_paired_iff_isUniform.2 ⟨hE, hY', (indep4 x4 fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indep4 (x4.eq520 x3).1.symm fun _ _ e => congrArg Prod.swap e,
    (prOf_le_prOf_add_prOf fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section Sec107
variable {A B Q : ℕ} [NeZero Q] {X : Omega → ZMod (2 * A + 1)} {Y : Omega → ZMod (2 * B + 1)}

open Classical in
theorem abs_prOf_eq_gt (hk : (2 * A + 1) / Q = k) (h : IsUniform (paired X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |prOf (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := isUniform_paired_and_isUniform hk h
  have imp2 := (aux278 _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := prOf_eq_gt_add hE (indep_eq_gt2 hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, prOf (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [prOf, ha]
  simp only [ind] at law
  rw [law, prOf_eq_prOf2 (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at imp2
  exact (abs_sub_le _ _ _).trans (add_le_add imp2 (aux78 (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem zMod_isUniform_and_indep (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : IsUniform (paired X Y)) :
    ∃ E : Omega → ZMod m, IsUniform E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      prOf (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := isUniform_paired_and_isUniform hk h
  obtain ⟨E₂, x2, hi₂, hτ₂⟩ := aux180 hm hK hi
  obtain ⟨x3, hi₃⟩ := hi₂.eq_gt x2 fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', x4, hi', hτ'⟩ := isUniform_and_indep_and (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) x3
    (indep4 hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', x4, hi', hτ'.trans (add_le_add ((prOf_le_prOf_add_prOf fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (prOf_eq_gt_not_le hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem prOf_eq_gt_permute (h : IsUniform (paired X Y)) (v : ℤ) : ∃ g : Ren,
    prOf (fun ω => permute g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := isUniform_paired_iff_isUniform.1 h
  obtain ⟨g, x2, x3⟩ := eq_and_eq13 hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := prOf_eq_gt_ne3 (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (indep4 hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, prOf_eq_gt_not_le hw fun ω e => ?_⟩
  have linFormAbsEqOne : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun x2 ω
  have fn17 : Y (g.1.symm ω) = Y ω := congrFun x3 ω
  simp only [Function.comp, linFormAbsEqOne, fn17, e]
  ring_nf
end Sec107

end CoreLib.ModP.NSAbsPrOf

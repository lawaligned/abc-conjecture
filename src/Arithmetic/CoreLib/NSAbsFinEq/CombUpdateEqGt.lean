module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAddFintype
open MetricCone ModP Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section IsUniform
variable {R : Type} [CommRing R] [Fintype R] {E : σ → Omega → R}

theorem isUniform_eq_gt4 (hE : IsUniform fun ω δ => E δ ω) (h6 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    IsUniform fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne h6.symm]
      right_inv := fun y => by simp [update_of_ne h6.symm] }
  convert hE.comp (cardDiv e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : Omega → R) => Z ω) E α _ δ

theorem isUniform_eq_gt5 (hE : IsUniform fun ω δ => E δ ω) (h6 : α ≠ γ) : IsUniform fun ω => (E α ω, E γ ω) :=
  hE.comp (cardDiv2 ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne h6.symm]⟩)
end IsUniform

section Sec46
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem aux345 {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * zModDefStruct β = zModDefStruct χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem eq_one_mul_zMod (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (zModDefStruct χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [zModDefStruct, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem isUnit_zMod_pow_sub {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have h8 : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 h8).pow_left)
  simpa using this
end Sec46

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → Omega → ZMod (p ^ n)}

def addMulDefImpOmega (E : σ → Omega → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : Omega) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def fn215 (E : σ → Omega → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → Omega → ZMod (p ^ n) :=
  update E α (addMulDefImpOmega E α γ s)
def fn114 (E : σ → Omega → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → Omega → ZMod (p ^ n) :=
  update (fn215 E α γ s) γ (addMulDefImpOmega E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem eq_update_eq_gt (s : ZMod p) : fn215 E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem eq_update_eq_gt_zMod_pow_sub (h6 : α ≠ γ) (s t : ZMod p) : fn114 E α γ s t = update (fn215 E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * fn215 E α γ s γ ω + 1 * fn215 E α γ s α ω := by
  rw [fn114]
  congr 1
  funext ω
  simp only [fn215, addMulDefImpOmega, update_self, update_of_ne h6.symm]
  ring

theorem comp_swap_eq (h6 : α ≠ γ) (s t : ZMod p) : fn114 E α γ t s ∘ Equiv.swap α γ = fn114 E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [fn114, fn215, update_of_ne h6]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [fn114, fn215, update_of_ne h6]
  · simp [fn114, fn215, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : IsUniform fun ω δ => E δ ω) (h6 : α ≠ γ)
include hE h6

omit [Fact p.Prime] in
theorem isUniform20 (s : ZMod p) : IsUniform fun ω δ => fn215 E α γ s δ ω :=
  eq_update_eq_gt (E := E) s ▸ isUniform_eq_gt4 hE h6 isUnit_one _

theorem isUniform16 {s t : ZMod p} (h : s ≠ t) : IsUniform fun ω δ => fn114 E α γ s t δ ω :=
  eq_update_eq_gt_zMod_pow_sub (E := E) h6 s t ▸ isUniform_eq_gt4 (isUniform20 hE h6 s) h6.symm (isUnit_zMod_pow_sub h) _

variable {W : ModP.ModPSystem p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ModP.CombFintypeImp W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem update_eq_gt_mul_add_mul {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, fn162 (fun j => w (α, l, j)) m ≤ fn162 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.eq_gt E w α γ β χ 0 h6 hE h

theorem comb_update_eq_gt {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, fn162 (fun j => w (α, l, j)) (m + 1) ≤ fn162 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (fn215 E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.eq_gt (fn215 E α γ s) w α γ β χ' 1 h6 (isUniform20 hE h6 s) h, fn215, update_idem]
  congr 2
  funext ω
  simp only [hs, addMulDefImpOmega, update_self, update_of_ne h6.symm, Fin.val_one, pow_one]
  ring

theorem comb_eq_comb (s : ZMod p) (h : ∀ l m, fn162 (fun j => w (α, l, j)) m ≤ fn162 (fun j => w (γ, l, j)) m) :
    𝒥.comb (fn215 E α γ s) w = 𝒥.comb E w := by
  rw [eq_update_eq_gt, update_eq_gt_mul_add_mul hE h6 𝒥 isUnit_one _ h]

theorem comb_eq_comb2 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, fn162 (fun j => w (γ, l, j)) m ≤ fn162 (fun j => w (α, l, j)) m) :
    𝒥.comb (fn215 E α γ s) w = 𝒥.comb (fn114 E α γ s t) w := by
  rw [eq_update_eq_gt_zMod_pow_sub h6, update_eq_gt_mul_add_mul (isUniform20 hE h6 s) h6.symm 𝒥 (isUnit_zMod_pow_sub hst) _ h]

theorem comb_eq_comb_eq {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, fn162 (fun j => w (γ, l, j)) m ≤ fn162 (fun j => w (α, l, j)) m) :
    𝒥.comb (fn215 E α γ t) w = 𝒥.comb (fn114 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb_eq_comb2 hE h6 𝒥 hst.symm h, ← comp_swap_eq h6 s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (isUniform16 hE h6 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end CoreLib.NSAbsFinEq.NSAddFintype

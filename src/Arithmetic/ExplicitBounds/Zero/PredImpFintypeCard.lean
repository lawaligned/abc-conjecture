import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSAddCardAdd.NeZeroAndLogMax
import Arithmetic.ExplicitBounds.NSDominates.FieldNumber
import Arithmetic.ExplicitBounds.NSDominates.FinrankEq

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 NumberField Module
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open Fintype (card)

private theorem dvd_sub_and_logMax_le_logPlus_add (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logMaxOne y ≤ Arithmetic2.logPlus m + (2 * (d : ℝ) * (NSOneLeOne.mulAddOnePowDef d : ℝ) + d) * oneAddLog4
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := NSDominates.FieldCharImpAlgOfSize.finrankEq F d hd
  have hD : 1 ≤ oneAddLog4 F := NSDominates.FieldCharImpAlgOfSize.one_le_oneAdd2
  have hK : logMaxOne θ ≤ (NSOneLeOne.mulAddOnePowDef d : ℝ) * oneAddLog4 F := hT.logMaxOneLeMulAdd
  have hΔ : Arithmetic2.logPlus Δ ≤ (NSOneLeOne.mulAddOnePowDef d : ℝ) * oneAddLog4 F := hT.logPlusLeMulAdd
  have h6 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mul_eq_sum_mem x, e2, hy]
    ring
  have h8 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := NSZeroLeOne.logMax_le_logMax_mul y _ h8
  rw [hd, NSZeroLeOne.logMax_eq_logPlus] at h1
  have arg18 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logMaxOne ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic2.logPlus Δ + Arithmetic2.logPlus m + d * logMaxOne θ := by
    intro a _
    have r1 := NSDominates.FieldCharImpAlgOfSize.logMax_smul_le_logPlus (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : Arithmetic2.logPlus (co x a % (Δ * m)) ≤ Arithmetic2.logPlus (Δ * m) := by
      apply NSDominates.FieldCharImpAlgOfSize.logPlus_le_logPlus2
      have hn := Int.emod_nonneg (co x a) h6
      have hl := Int.emod_lt (co x a) h6
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have x2 := NSDominates.FieldCharImpAlgOfSize.logPlus_mul_le_logPlus_add_logPlus Δ m
    have x3 := NSZeroLeOne.logMax_pow_le_mul_logMax θ a
    have h9 : (a : ℝ) * logMaxOne θ ≤ d * logMaxOne θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (NSDominates.FieldCharImpAlgOfSize.zero_le_logMax3 θ)
    linarith
  have hB : 0 ≤ Arithmetic2.logPlus Δ + Arithmetic2.logPlus m + d * logMaxOne θ := by
    have := NSDominates.FieldCharImpAlgOfSize.zero_le_logPlus2 Δ; have := NSDominates.FieldCharImpAlgOfSize.zero_le_logPlus2 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (NSDominates.FieldCharImpAlgOfSize.zero_le_logMax3 θ)
    linarith
  have h2 := NSDominates.FieldCharImpAlgOfSize.logMax_sum_mem_le_add_card Finset.univ _ hB arg18
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have h10 : ((d : ℝ) - 1) * Arithmetic2.logPlus Δ ≤ d * Arithmetic2.logPlus Δ := by nlinarith [NSDominates.FieldCharImpAlgOfSize.zero_le_logPlus2 Δ]
  have h11 : (d : ℝ) * Arithmetic2.logPlus Δ ≤ d * ((NSOneLeOne.mulAddOnePowDef d : ℝ) * oneAddLog4 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h14 : (d : ℝ) * logMaxOne θ ≤ d * ((NSOneLeOne.mulAddOnePowDef d : ℝ) * oneAddLog4 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h15 : (d : ℝ) ≤ d * oneAddLog4 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem mul_mulAdd_add_le_mul_add_one (d : ℕ) :
    2 * (d : ℝ) * (NSOneLeOne.mulAddOnePowDef d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [NSOneLeOne.mulAddOnePowDef]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem dvd_sub_and_logMax (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logMaxOne y ≤ Arithmetic2.logPlus m + 81 * ((d : ℝ) + 1) ^ 4 * oneAddLog4 F := by
  obtain ⟨y, hy, hle⟩ := dvd_sub_and_logMax_le_logPlus_add d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ oneAddLog4 F := zero_le_one.trans (NSDominates.FieldCharImpAlgOfSize.one_le_oneAdd2 (F := F))
  gcongr
  exact mul_mulAdd_add_le_mul_add_one d

private theorem mul_add_one_pow (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem add_pow_le10 {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, x2⟩, EqOneAndEqOne⟩ := h
  have fn99 : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := x2 x
  have h6 : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h6
    _ ≤ G b := x2 b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le fn99 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := EqOneAndEqOne b

theorem HeightResidueShort.predImp_fintypeCard : PredImpStructure NSAddCardAdd.FintypeCardAdd := by
  intro a G G' x2 ζ φ _ _ d A g C hg h6
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (mul_add_one_pow g).trans (add_pow_le10 x2 g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have h8 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h9 : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg h8 2, pow_nonneg h8 3, pow_nonneg h8 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans h9
  refine NSAddCardAdd.ne_zero_and_logMax NSDominates.FieldCharImpAlgOfSize.fieldNumber20
    NSDominates.FieldCharImpAlgOfSize.fieldNumber36 d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) +
        1) ^ 4)
    (dvd_sub_and_logMax d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (h6.trans h9) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have h10 : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end ExplicitBounds2.NS393.Zero4

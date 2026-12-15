import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSDominates.FinrankEq

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 NumberField Module
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)

private theorem le95 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem le_pow3 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le95 hG _)

private theorem mul_add_one_pow_le {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact le_pow3 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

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

theorem HeightResidueShort.predImp_fieldNumber2 : PredImpStructure NSAddCardAdd.FieldNumberFieldNe := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := dvd_sub_and_logMax_le_logPlus_add _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ oneAddLog4 F := zero_le_one.trans (NSDominates.FieldCharImpAlgOfSize.one_le_oneAdd2 (F := F))
  have h1 := mul_mulAdd_add_le_mul_add_one (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast mul_add_one_pow_le h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end ExplicitBounds2.NS393.Zero4

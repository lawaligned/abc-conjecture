module

public import Arithmetic.CoreLib.FinAddFinFinOption.ExistsZeroPowPushEqEq
public import Arithmetic.CoreLib.LenNeZero
public import Arithmetic.CoreLib.NSAbsSumMem.ExpSubMulLe
public import Arithmetic.CoreLib.ZeroSubZeroFalseZero
import Arithmetic.CoreLib.NSAbsSumMem.ZeroLtMemEqPushFin

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace NSAbsSumMem
open Counting finAddFinFinOption

private theorem mul19 {P : Type} (F : ImpZeroImp P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : LabelledNetwork κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (defSumLogStruct (fn107 κ Q) y) := by
  have h : ExistsImpEqGtDef (falseEqTrue2 (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : LabelledNetwork κ)) fun _ => Q) (fn107 κ Q) :=
    ExistsImpEqGtDef.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [falseEqTrue2, fn107]
  refine le_trans (le_of_eq ?_) (F.eq52 h.eq52 y)
  simp [F.falseEqTrue2, hy]

theorem not_existsFlat_memEq (h : ¬ ExistsZeroLt) : ¬ ExistsFlatStruct memEqNorm_numTheorem := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, x2⟩ := sum_load_mul_dist κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toImpZeroImp.pullback pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [ImpZeroImp.pullback_eq, F.eqDist]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, x3, tendstoAtTop, x4, hL⟩, hu, huc⟩ := ((and_le_and2 h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, x5, hH⟩ := eq_sum_and_zero x3 L x4
  have field51 := Real.log_two_gt_d9
  have x6 := Real.log_two_lt_d9
  have hle := NSFinImpZero.zeroLt_memEq_push_fin (β := β) hpos (by omega) x2 hu x3 tendstoAtTop x5 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have h6 := ImpZeroImp.Struct19.le' (F := G) (ImpZeroImp.Struct19.pullback hF pos) (integral_len.powerOf β)
    (powerOf_ne_zero (len_ne_zero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := mul19 G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.defSum_len_le_add (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at h6
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at h6
  nlinarith

theorem not_existsImp_memEq (h : ¬ ExistsZeroLt) : ¬ ExistsImpZeroFin memEqNorm_numTheorem := fun h' => not_existsFlat_memEq h h'.aux38

theorem zeroLt32 (h : ¬ ExistsZeroLt) : ZeroLtImpExistsOne := zeroLt19 (not_existsImp_memEq h)

theorem existsGe2 (h : ¬ ExistsZeroLt) : ExistsGeExists := existsGe (not_existsImp_memEq h)

end NSAbsSumMem

end CoreLib

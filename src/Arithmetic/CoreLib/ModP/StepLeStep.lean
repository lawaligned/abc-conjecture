module

public import Arithmetic.CoreLib.ModP.SumMemRangeDimOfStep
public import Arithmetic.CoreLib.ModP.ISupLtLtSub
public import Arithmetic.CoreLib.ModP.Lemmas10
public import Arithmetic.CoreLib.FinSystem.IsComplStepSub
public import Arithmetic.CoreLib.ModP.MulAddModP

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
open ProjLine FinSystem MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem pow_mul_eq_mulAdd {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = mulAddModP K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have h6 : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [mulAddModP, ← add_pow_mul_eq K p _ hn k, ← h6, ← pow_mul_eq_div_pow, Ring.choose_natCast, Int.cast_natCast]

variable (T : Pred8 M) (G : ImpIdemMulEqNe M) {Pred53 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem val_mul_add_mapEnd (h₁ : ∀ i, G.ltLt i ≤ Pred53 i) (h₂ : ∀ i, Pred53 i ≤ G.ltLt (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (h6 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.iSupGeDef (H + 1))
    (h8 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ Pred53 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).mapEnd (G.aux43 (mulAddModP K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ iSupLtLtSub G Pred53 N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := mem_oneComap_val_iff.1 (mem_one_iff_mem_oneComap.1 hy)
  obtain ⟨hf, x2⟩ := mem_struct_one_iff.1 hf
  have fn136 : (G.aux43 (mulAddModP K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ oneComapEqGt (iSupLtLtSub G Pred53 N) := by
    refine aux_one_sum_sub G h₁ h₂ fun H hH i => ?_
    have h9 : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (oneComap_le_oneComap ((T.x₀.anti (by exact_mod_cast hi)).trans (h6 H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (oneComap_le_oneComap ((T.x'.anti ?_).trans (h8 H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (pow_mul_eq_mulAdd p hn (by linarith) (by linarith)))
  have := add_mem (oneComap_le_oneComap (le_sup_left (b := iSupLtLtSub G Pred53 N)) (x2 (p ^ q * n))) (oneComap_le_oneComap le_sup_right fn136)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem rel_mapEnd_sub_mapEnd_le (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.mapEnd f ≤ P' ⊔ B) :
    ModularVal.rel (P.mapEnd f : M.Sub Unit) P' ≤ dimOf P - dimOf Y + dimOf B := by
  refine (ModularVal.rel_le_rel_add_rel (L := M.Sub Unit) _ (Y.mapEnd f) _).trans (add_le_add ?_ ?_)
  · rw [ModularVal.rel, inf_eq_right.2 (LatticeSystem.Sub.mapEnd_le_mapEnd f hY)]
    exact dimOf_eq_mapEnd_sub f hY
  · refine (ModularVal.rel_le_rel7 h _).trans ?_
    rw [ModularVal.rel_eq_sub, sup_right_comm, sup_idem, eq_dimOf, eq_dimOf]
    linarith [dimOf_le_dimOf_add_dimOf P' B]

theorem step_eq_step9 (R : ℕ) (z : M.F) (m : ℤ) :
    (fn54 R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem step_le_step4 {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (fn54 R z).step m ≤ z.step m := by
  rw [step_eq_step9, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem step_le_step5 {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (fn54 R z).step m := by
  rw [step_eq_step9, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure Struct47 (M : FinSystem.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : ImpIdemMulEqNe M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.iSupGeDef i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.ltLt i = L'.step (-(i * h))

namespace Struct47
variable (S : Struct47 M)

theorem isCompl_step_step_one {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((fn54 R (Λ • S.L₀)).step m) ((fn54 R ((Λ • S.L').aux30 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, step_eq_step9, step_eq_step9]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), RFiltration.aux_step_eq_step_sub,
      RFiltration.smul_step_step hΛ, RFiltration.smul_step_step hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def fn225 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : Pred8 M :=
  ⟨fn54 R (Λ • S.L₀), fn54 R ((Λ • S.L').aux30 1), fn54 R (Λ • S.L₁), R, integralIn10 _ _,
    integralIn10 _ _, integralIn10 _ _, S.isCompl_step_step_one hΛ R⟩

def Pred53 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem rel_step_mapEnd_aux_mulAdd_sub_one {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (h6 : 0 < W) (h8 : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (fn94 : v ≠ 0) :
    ModularVal.rel ((S.L₁.step β).mapEnd (S.G.aux43 (mulAddModP K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (nrm (S.fn225 hΛ R).x₁ ^ 2 - nrm ((S.fn225 hΛ R).eq27.eqGtTheoremPred.eq20 v) ^ 2) / 2 / W ^ 2 + dimOf (iSupLtLtSub S.G (S.Pred53 θ) N) := by
  have h9 : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have h10 : 0 ≤ θ := (mul_nonneg_iff_of_pos_left h9).1 (hW ▸ W.cast_nonneg)
  have h11 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast h8) h9
  have h14 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast h6.trans_le h8
  have h15 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast h8
  obtain ⟨hβ₁, x2⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.fn225 hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.pow_along fn94 (s₀ := s₀) h6 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := val_mul_add_mapEnd p T S.G (Pred53 := S.Pred53 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (step_le_step5 (Λ • S.L₁) (by omega))
      rw [RFiltration.smul_step_step hΛ]
      refine S.L₁.anti ((div_le_iff₀' h9).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (step_le_step4 (Λ • S.L₁) (by omega)).trans ?_
      rw [RFiltration.smul_step_step hΛ]
      refine S.L₁.anti ((le_div_iff₀' h9).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (ModularVal.rel_le_rel7 (LatticeSystem.Sub.mapEnd_le_mapEnd _ low) _).trans ((ModularVal.rel_le_rel3 _ high).trans
      ((rel_mapEnd_sub_mapEnd_le _ (val_le _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (step_le_step4 (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [RFiltration.smul_step_step hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (step_le_step4 _ (by nlinarith)).trans (le_of_eq ?_)
    rw [RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step hΛ, Pred53, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end Struct47
end CoreLib.ModP.NSMapEndLe

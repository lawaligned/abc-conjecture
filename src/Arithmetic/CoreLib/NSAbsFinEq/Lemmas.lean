module

public import Arithmetic.CoreLib.NSAbsFinEq.InnerEqSumFin

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSPred9
open UltrafilterFilterLeAtTopImp Function

variable {R : UltrafilterFilterLeAtTopImp} {σ : Type}

theorem zero_le51 (𝔭 : fn3) (i : ℕ) : 0 ≤ 𝔭.eq6 i := by
  cases 𝔭 <;> simp [fn3.eq6]

theorem pred_smul {Y : impOmegaImp} {N N' : ℕ → ℝ} (h : R.Pred2 Y N) (u : impTheoremOmega)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Pred2 (u • Y) N' := by
  refine EqFilterEq.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, smul_eq_mul4, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def eq_gt [DecidableEq σ] (α γ : σ) (u : impTheoremOmega) (Z : σ → impOmegaImp) : σ → impOmegaImp := update Z α (Z α + u • Z γ)

section Sec10
variable [DecidableEq σ] {α β γ : σ}

theorem eqGt_sub_eq (h6 : α ≠ γ) (u : impTheoremOmega) (Z : σ → impOmegaImp) : eq_gt α γ u (eq_gt α γ (-u) Z) = Z := by
  simp [eq_gt, h6.symm]

theorem eqGt_sub_eqGt_sub (hαβ : α ≠ β) (h8 : β ≠ γ) (hαγ : α ≠ γ) (u v : impTheoremOmega) (Z : σ → impOmegaImp) :
    eq_gt α β (-u) (eq_gt β γ (-v) (eq_gt α β u (eq_gt β γ v Z))) = eq_gt α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, eq_gt, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne h8.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, eq_gt, update_self, update_of_ne hαβ.symm, update_of_ne h8.symm, update_of_ne hαγ.symm]
      module
    · simp only [eq_gt, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem locAnd7 {Z : σ → impOmegaImp} {s} (h : R.LocAndFilterLe Z s) (h6 : α ≠ γ) {u : impTheoremOmega}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.LocAndFilterLe (eq_gt α γ u Z) s := by
  refine (locAnd_update_eq_gt h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ h6.symm)) ⟨1, ?_⟩).1
  refine pred_smul (h.pred16 γ).fn45 u ?_
  filter_upwards [hu, NSPred7.zero_lt7] with i hi tendstoAtTop
  rw [le_div_iff₀ tendstoAtTop]
  linarith

variable (W : ConeActMulAction R) (𝔭 : fn3) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def Pred64 (α γ : σ) (u : impTheoremOmega) : Prop := ∀ Z : σ → impOmegaImp, R.LocAndFilterLe Z s →
  R.LocAndFilterLe (eq_gt α γ u Z) s ∧ W.ν 𝔭 (W.K (eq_gt α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem Pred64.pred_mul2 (hαβ : α ≠ β) (h8 : β ≠ γ) (hαγ : α ≠ γ) {u v : impTheoremOmega} (hu : Pred64 W 𝔭 s a α β u)
    (hu' : Pred64 W 𝔭 s a α β (-u)) (fn94 : Pred64 W 𝔭 s a β γ v) (hv' : Pred64 W 𝔭 s a β γ (-v)) :
    Pred64 W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := fn94 Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← eqGt_sub_eqGt_sub hαβ h8 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem pred_and_pred_sub {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (h6 : α ≠ γ) (hE : W.Pred28 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.eq6 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : field33 (fun j => a (α, j)) fun j => a (γ, j)) :
    Pred64 W 𝔭 s a α γ 𝔭.eq6 ∧ Pred64 W 𝔭 s a α γ (-𝔭.eq6) := by
  have habs : ∀ i, |(𝔭.eq6 i : ℝ)| = 𝔭.eq6 i := fun i => abs_of_nonneg (by exact_mod_cast zero_le51 𝔭 i)
  have step : ∀ Z, R.LocAndFilterLe Z s → W.ν 𝔭 (W.K (eq_gt α γ 𝔭.eq6 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a h6 h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨locAnd7 h h6 (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.LocAndFilterLe (eq_gt α γ (-𝔭.eq6) Z) s :=
    locAnd7 h h6 (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', eqGt_sub_eq h6]⟩

theorem pred_zero_add_one_pow_add_one {𝔖 r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    Pred64 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.eq6 ^ (k + 1)) ∧ Pred64 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.eq6 ^ (k + 1)) := by
  have step : ∀ k < r, Pred64 W 𝔭 s a (e k) (e (k + 1)) 𝔭.eq6 ∧ Pred64 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.eq6) := by
    intro k hk
    refine pred_and_pred_sub hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact field_add_one _ _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.pred_mul2 h₁ h₂ h₃ p' q q', p'.pred_mul2 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
end Sec10

theorem pow_mul_exp_le_exp {W : ConeActMulAction R} {𝔭 : fn3} {𝔖 r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.eq6 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendsto_filter_atTop.eventually_ge_atTop 1] with i h₁ h₂ tendstoAtTop
    have h0 : (0 : ℝ) ≤ 𝔭.eq6 i := by exact_mod_cast zero_le51 𝔭 i
    have h₃ : 𝔭.eq6 i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) tendstoAtTop
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end CoreLib.NSAbsFinEq.NSPred9

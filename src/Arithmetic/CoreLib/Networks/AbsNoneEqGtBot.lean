module

public import Arithmetic.CoreLib.Networks.FinsetInlFalse

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset BitIdx} {j : ℕ} {L : ℝ}

def absNoneEqGtBot (x : κ → VarPath BitIdx) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) : OptionImpSetoid κ E (CMFieldProperties I j)
  | none => ⊥
  | some q => Setoid.ker (CMFieldProperties.fn225 (x q.1 q.2))

def prodEqGtTheoremVarPath (R : OptionImpSetoid κ E Ω) (x' : VarPath BitIdx) (I : Finset BitIdx) (j : ℕ) : OptionImpSetoid κ E (Ω × CMFieldProperties I j) := fun q =>
  (R q).prod (absNoneEqGtBot (fun _ => x') I E j q)

theorem prodEq_iff_one_and {R : OptionImpSetoid κ E Ω} {x' : VarPath BitIdx} {q} {a b : Ω × CMFieldProperties I j} :
    prodEqGtTheoremVarPath R x' I j q a b ↔ R q a.1 b.1 ∧ absNoneEqGtBot (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem mul_logRatio_pow_le_mul_log_card (hj : #I ≤ j) : fn83 I j * logRatio j ^ 2 ≤ 2 * Real.log (Fintype.card (ImpFinSize I)) := by
  have := CMFieldProperties.nonempty6 hj
  have h1 : Fintype.card (CMFieldProperties I j) ≤ Fintype.card (ImpFinSize I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : fn83 I j ≤ 2 ^ j * Real.log (Fintype.card (ImpFinSize I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [logRatio, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : VarPath BitIdx}

theorem eq181 (he : Zero4 E n e) (hx : x'.PosPath) (hE : MemZeroLt x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', absNoneEqGtBot (fun _ => x') I E j q ω ω' ↔
        ∀ k, absNoneEq2 q ∈ absEqInr E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * logRatio j / 2 * Real.log (N k) = logRatioDivMul x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → VarT BitIdx := Fin.snoc (α := fun _ => VarT BitIdx) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have h6 : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ ofCoords I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := eq339 hj Y h6 h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inl_mem_absEq _))⟩
    · obtain ⟨α, rfl⟩ := he.eq217 ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inr_mem_absEq_iff (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logImageCMFieldProperties (Y m) I j) (by rw [hl, logImage_top_eq_zero])
    rw [logRatio_eq_logRatio_div hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem Struct51.prodEq_eq_gt_add (C : Struct51 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : OptionImpSetoid κ E Ω)
    (hC : FinsetInlFalse C.φ j L) (he : Zero4 E n e) (hL : 0 < L) (hx : x'.PosPath) (hE : MemZeroLt x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.fn247 (prodEqGtTheoremVarPath R x' I j) β = C.fn247 R fun i => β i + γ) ∧ L * fn83 I j + logRatioDivMul x' I j ≤ γ ∧
      γ ≤ L * fn83 I j + logRatioDivMul x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (ImpFinSize I)) / L := by
  have := CMFieldProperties.nonempty6 hj
  obtain ⟨N, fr, hfr, hA⟩ := eq181 (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have x2 (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : fn83 I j = ∑ k, Real.log (N k) := by
    rw [fn83, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (absEqInr E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.eq248 (R' := fun q => (prodEqGtTheoremVarPath R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.eq_gt_add_sum R N hN _ (fun _ => inl_mem_absEq _) (fun q a b => prodEq_iff_one_and.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.add_mul_logRatio_div he hL k).1 (x2 k)]
  · have h1 : ∑ k, C.φ.g (absEqInr E (e k)) * Real.log (N k) ≤
        L * fn83 I j + logRatioDivMul x' I j + (e (Fin.last n) * logRatio j) ^ 2 / (4 * L) * fn83 I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.add_mul_logRatio_div he hL k).2 (x2 k)]
    have h2 := mul_le_mul_of_nonneg_left (mul_logRatio_pow_le_mul_log_card hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (ImpFinSize I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (ImpFinSize I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (ImpFinSize I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * logRatio j) ^ 2 / (4 * L) * fn83 I j =
        e (Fin.last n) ^ 2 / (4 * L) * (fn83 I j * logRatio j ^ 2) := by ring
    linarith

end CoreLib.Networks.NSFinsetInlFalse

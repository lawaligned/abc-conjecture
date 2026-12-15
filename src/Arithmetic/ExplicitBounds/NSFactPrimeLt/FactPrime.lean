import Arithmetic.ExplicitBounds.NSFactPrimeLt.AbsInrInlEqGt
import Arithmetic.ExplicitBounds.NSFactPrimeLt.EqInnerBoundEq
import Arithmetic.ExplicitBounds.NSFactPrimeLt.MemWtLEIndWtMul
import Arithmetic.ExplicitBounds.NSAbsInlEq.PowMulPowAbsInlEq
import Arithmetic.ExplicitBounds.NSFactPrimeLt.FintypeDecidable
import Arithmetic.ExplicitBounds.NSFactPrimeLt.FintypeCard2
import Arithmetic.ExplicitBounds.NSFactPrimeLt.AbsAtomAbsInrFoldrSupLe
import Arithmetic.ExplicitBounds.NSFactPrimeLt.FintypeCard
import Arithmetic.ExplicitBounds.NSFactPrimeLt.ImpFintype
import Arithmetic.ExplicitBounds.NSFactPrimeLt.FintypeOne
import Arithmetic.ExplicitBounds.NSAux.FintypeDecidable
import Arithmetic.ExplicitBounds.NSAux.FintypeImp
import Arithmetic.ExplicitBounds.NSAux.FintypeMv
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemWell

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple NSAux11
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Assembly Arithmetic2.E
open CoreLib.JetTheory (Term)
open CoreLib.ModP (Fbar)

section
variable [Pred13] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem eqInr_inl_allAtoms_absEq (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ eqZeroOneMul k s) (x : ImpFinImpFinMul ι φ s k)
    (i : Fin s)
    (P : Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k))))
    (hP : P.AllAtoms (AbsEqGt a)) : ((eqInrInl κ n x i P).K (.inl ())).AllAtoms (AbsEqGt a) := by
  have h0 := NSAnd7.zero_le_eqZero3 (s := s) hk
  have two : a ≤ 2 * eqZeroOneMul k s := by linarith
  refine (Term.foldrSup_allAtoms_allAtoms_allAtoms ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold foldrSupAtomInrEqGt
  refine (Term.foldrSup_allAtoms_allAtoms_allAtoms ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem absZero_allAtoms_absEq (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ eqZeroOneMul k s)
    (x : ImpFinImpFinMul ι φ s k) :
    ∀ j : ℕ, (absZeroEqGtAtomInl κ n x j).AllAtoms (AbsEqGt a)
  | 0 => ha
  | j + 1 => by
    rw [NSAnd7.absZero_add_one_eq_lt_absZero_eqInr]
    split_ifs with h
    · exact ⟨absZero_allAtoms_absEq hk ha x j, eqInr_inl_allAtoms_absEq hk ha x ⟨j, h⟩ _
          (absZero_allAtoms_absEq hk ha x j)⟩
    · exact absZero_allAtoms_absEq hk ha x j

theorem memRules_eqStruct_absInr (hk : 1 ≤ k) (he : 0 ≤ e) (field32 : (2 * s + 8) * e ≤ eqZeroOneMul k s)
    (x : ImpFinImpFinMul ι φ s k) :
    MemRulesMul (eqStructEq ι κ φ n s k x) (absInrInlEqGt e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ eqZeroOneMul k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) field32
  obtain ⟨h₁, h₂⟩ := mul_le_absInr_inr (ι := ι) (B := NSAux11.cardFin ι n s k) he i
  have one : (1 : ℝ) ≤ Pred13.sz k := by
    exact_mod_cast (show 1 ≤ Pred13.sz k by have := Pred13.le24 k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [NSAnd7.eqZero_le_one (s := s) hk]) one), two,
    eqInr_inl_allAtoms_absEq hk two x i _ (absZero_allAtoms_absEq hk two x i)⟩

theorem memNull2 (span : FactPrimeLtImp) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : LePosZero ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : PointBounds ι s (NSAux11.cardFin ι n s k) →
        Struct16 ι κ φ s → ℤ}
    {len : Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k))) →
        Term (Constraint (Struct16 ι κ φ s) (PointBounds ι s (NSAux11.cardFin ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Pred13.sz k < p) (hN : (Pred13.sz k : ℝ) ≤ N) (h6 : N ^ 3 ≤ p)
    (hy : ModEqZMODPow p n y' (absEqZero (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (field32 : (2 * s + 8) * e ≤ eqZeroOneMul k s)
    (oneDefFintype : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / eqZeroOneMul k s) ≤ Pred13.sz k)
    (field133 : NonnegZeroLe p (absInrInl ι κ φ n s) N e (Pred13.sz k) y' len) {x : ImpFinImpFinMul ι φ s k}
    {dp : PointBounds ι s (NSAux11.cardFin ι n s k) → Struct16 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (h8 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (f3 : FinEqTrueImpZero x dq)
    (hR : MemRulesMap (eqStructEq ι κ φ n s k x) (absInrInlEqGt e) len dp (2 * e) (1 / (Pred13.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (f4 : FinEqTrue x g τ γ) :
        MemNullFbar n s k p z ρ u g τ γ := by
  intro F hF
  by_contra h9
  obtain ⟨i, hi, G, hG, h10⟩ := fbar_eq_gt_ne p _ τ γ _ _ s F hF h9
  have hk : 1 ≤ k := hn.trans_le hnk
  have h11 : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < Pred13.sz k by have := Pred13.le24 k; omega)) hN
  have three : 3 * e ≤ eqZeroOneMul k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) field32
  let i' : Fin s := ⟨i, hi⟩
  have eq_zero_and_pderivEq := fintypeDecidable53 fintypeDecidable36 fintypeCard2 fintypeImp22
      fintypeDecidable52
      fintypeDecidable48 fintypeDecidable44 ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' f4
    (fun c => (hρ c).1) hu hp hN h6 hy i' (fun _ => G) (fun _ => hG)
  have e3 : ev (Fbar p) (absInrInl ι κ φ n s) (intPt p (Fbar p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (eqZeroMulDef k s (i' + 1) N), renameInlOneEq (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [fbar_absInr_intPt_fbar p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h10
  obtain ⟨-, ok, short, -⟩ := NSNumAtomsFoldr.problemWell _
      ((fintypeCard3 ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := field133.lower (.inr (.inl i')) (filterEqGtAbsInr κ i') _ (eqInrAbsZeroInl κ n x i') _
      ⟨_, NSAnd7.inr_struct_mem_filterEq2 i'⟩
    (mul_le_absInr_inr (ι := ι) (B := NSAux11.cardFin ι n s k) he i').1 ok short e3 fun R
        hR => eq_zero_and_pderivEq R
      (mem_wtLE_indWt_mul p _ (filterEqGtAbsInr (ι := ι) (φ := φ) κ i') h11.le
          (three.trans (eqZero_le_oneAdd hL.pos _)) hR).1
      (mem_wtLE_indWt_mul p _ (filterEqGtAbsInr (ι := ι) (φ := φ) κ i') h11.le
          (three.trans (eqZero_le_eqZero2 k s _)) hR).2
  exact low.not_gt (len_atom_inr_inl_filterEq_absInr_inr span hL hk hn hρ hu hp h11 hy he field32 oneDefFintype field133 h8 f3 hR i')

theorem ratCriterion_add_one_mul (span : FactPrimeLtImp) {J₀ J₁ Q : ℕ} (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * Pred13.sz k ≤ J₁) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : LePosZero ι κ φ n s k) (he : 0 ≤ e)
    (field32 : (2 * s + 8) * e ≤ eqZeroOneMul k s) (oneDefFintype :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / eqZeroOneMul k s) ≤ Pred13.sz k)
    (hF : ∀ x : ImpFinImpFinMul ι φ s k, (eqStructEq ι κ φ n s k x).WellFormed →
        (∀ l, (eqStructEq ι κ φ n s k x).τ l ≤ 1) →
      MemRulesMul (eqStructEq ι κ φ n s k x) (absInrInlEqGt e) e →
          LeImpNe (eqStructEq ι κ φ n s k x) (absInrInlEqGt e) e J₀ Q) :
    RatCriterion ι κ φ n s k J₁ ((Q + 1) * Pred13.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ h8 hM h9
  have h10 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have tendstoAtTop : (((Q + 1) * Pred13.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have h11 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := fintypeCard3 ι κ φ n s k hι hκ hφ hn hnk hL
  have h14 : 1 ≤ Pred13.sz k := le_trans h11 hk.le
  have h15 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h14) tendstoAtTop
  obtain ⟨x, hA, hG, -⟩ := fintypeCard ι φ s k hι hφ h11 hs g τ γ
      (fun j f => logPlus (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((h8 j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) h15.le, by
      rw [div_le_iff₀ h15]; linarith [((h8 j hj).1 f).2.2.2]⟩, (h8 j hj).2.2.1,
          (h8 j hj).2.2.2⟩)
  have hM' : logPlus M ≤ ((eqStructEq ι κ φ n s k x).k : ℝ) * J :=
    h9.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h15.le)
  obtain ⟨q, hq, x2, x3, x4⟩ := hF x (hwf x) (fintypeOne ι κ φ n s k x h11)
      (memRules_eqStruct_absInr h11 he field32 x) J h10 M hM hM'
  refine ⟨q, hq, x2, x3, ?_⟩
  intro y ex ρ x5 hρ x6
  obtain ⟨p, hp, N, x7, hkp, h16, h6, x8⟩ := x4 _ _
    (impFintype11 fintypeMv2 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x tendstoAtTop hτ
      (fun j hj => ⟨(h8 j hj).1, (h8 j hj).2.1⟩) x2 x5 (fun i => (hρ i).1) x6 hA)
  refine ⟨p, hp, x7, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => x7 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, x9⟩ := NSAbsInlEq3.powMul_pow_absInl_eq ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) x6 hz
  obtain ⟨len, field133, rules⟩ := x8 _ hrep
  exact memNull2 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, x9 c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact h11) hkp h16 h6
        (fun _ _ => Int.ModEq.refl _) he field32 oneDefFintype field133
    (dq := fun i f => logPlus (w i f) / J) (fun _ _ => rfl) hG rules hA

end

theorem mul_add_mul_one {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (mulAddPow2 s k : ℝ)) ≤
    eqZeroOneMul k s := by
  have q := mul_pow_add_mul_pow_add_le k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ mulAddPow2 s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [mulAddPow2, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [eqZero_eq_one_div_mul_mul k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold mulAddPow2; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem mul_mul_pow {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / eqZeroOneMul k s) ≤
        AbcSetup.innerBound a s n k := by
  have q := mul_pow_add_mul_pow_add_le k
  have hX := mul_pow_mul_pow_add_mul_pow (s := s) hk le_rfl
  rw [eqZero_eq_one_div_mul_mul k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      AbcSetup.innerBound a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize AbcSetup.innerBound a s n k = R at h
  exact_mod_cast h

theorem ratCriterion_add_one_mul_innerBound (hS : AuxPoly.FactPrimeLt AuxPoly.fn259) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * AbcSetup.innerBound a s n k ≤ J₁)
    (hF : ∀ (T : Problem) (eq45 : T.V → ℝ), T.n = n → T.k =
        AbcSetup.innerBound a s n k → T.WellFormed →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ mulAddPow2 s k →
      MemRulesMul T eq45 (1 / mulAddPow2 s k) → LeImpNe T eq45 (1 / mulAddPow2 s k) J₀ Q) :
    RatCriterion ι κ φ n s k J₁ ((Q + 1) * AbcSetup.innerBound a s n
        k) := by
  letI := eqInnerBoundEq a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have field167 : LePosZero ι κ φ n s k :=
    lePos hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (AuxPoly.fn259 (Fintype.card ι) n (divEqZeroDef k s))
          (mulSectionVariable (Fintype.card ι) n (divEqZeroDef k s)))
  have four : 4 ≤ mulAddPow2 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine ratCriterion_add_one_mul (factPrime_eqInner a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk field167
    (by positivity) (mul_add_mul_one hk hs) (mul_mul_pow hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (Struct16 ι κ φ s) ≤ _
  exact card_struct_le_mul hι hκ hφ ha

theorem factPrime9 : FactPrimeImpProblemImp := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  ratCriterion_add_one_mul_innerBound hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T eq45 x2 x3 wf hτ hc hE sp => by simpa only [x2, x3] using hF T eq45 _ _ wf hτ hc hE sp

end ExplicitBounds2.NSFactPrimeLt

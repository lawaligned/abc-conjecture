module

public import Arithmetic.CoreLib.ModP.OneInvPowLamPow
public import Arithmetic.CoreLib.ModP.NrmPowLeNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)

theorem one16 {s : Sc} {𝒮 : fn2 A n C₀ s} {j : ℕ} {B : boxAddOne s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : One2 d 𝒮 B G ε D) (hε : ε ≤ ε') : One2 d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem struct16 {s : Sc} (hs : LeLamMulPowLe s) {𝒮 : fn2 A n C₀ s} {j : ℕ} {B : boxAddOne s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : Struct43 d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    Struct43 d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.zero_lt_lam.le
  ⟨h.rat.mono hR hD, h.distCondProjLe, h.shadow.mono hε fun _ ⟨yo, sh, range, imp2⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, imp2.trans hl⟩⟩

theorem pred_add_mul_add {s : Sc} {p : Nat.Primes} (S : Struct63 (p := p) (A.res p) n s.lam s.invPow) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (Omega → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (imp2 : dist y (S.fn271 (yo B.X)) ≤ δ)
    (lift : ∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist G (S.fn271 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • G)) (y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • G) ≤ e) :
    Pred38 S.T s j (e + 2 * δ + 2 * (upperEndToNNRealDefToNNGe s.invPow s.lam * ε)) q' yo := by
  set ϱ := upperEndToNNRealDefToNNGe s.invPow s.lam
  have hX := isUniform_coordOf hq B.field84
  have hY := loc_toInt (isUniform_coordOf hq' B.field67).1
  have close : ∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist (y ⊞₂ ϱ • G) (S.fn271 (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.eq539, S.smul_eq_smul43]
    refine (dist_dist2 _ _ _ _).trans (add_le_add imp2 ?_)
    rw [MetricCone.dist_smul_eq_mul_dist]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist (yo (permute (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have i1 : IsUniformEqGtAnd s (permute (B.g p)⁻¹ E) (toInt B.Y) := by
      have := hE.permute hY (B.g p)⁻¹
      rwa [show permute (B.g p)⁻¹ (toInt B.Y) = toInt B.Y from
        congrArg toInt ((congrArg (permute (B.g p)⁻¹) (B.permuteCoordOfField p).symm).trans (permute_inv_permute_eq _ _))] at this
    have one3 : yo (permute (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (permute (B.g p)⁻¹ E)) := by
      rw [smulEqSmul, smul_comm, eqv _ _ hX, (S.T.eqvIs3 j hj).eqv _ _ i1.1, permute_inv_eq]
    have h₁ := close _ i1
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [one3, ← S.dist_eq_dist9, S.smul_eq_smul36]
    linarith [close E hE, dist_triangle4 (B.g p • S.fn271 (yo B.X ⊞₂ ϱ • S.T.G j (permute (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.fn271 (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.isUniform hq hq').1 hXY.1 fun c => ((B.isUniform hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = permute g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = permute g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have i1 : IsUniformEqGtAnd s (permute g⁻¹ E) (toInt B.Y) := permute_inv_permute_eq g (toInt B.Y) ▸ hE.permute (hY.permute g) g⁻¹
  have shift : (fn210 (permute g B.X) fun ω => (p : ℕ) * toInt (permute g B.Y) ω) = permute g (permute (B.g p) B.X) := by
    rw [B.permuteCoordOfFieldEqCoordOf]
    rfl
  have := box _ i1
  rwa [← dist_smul g, smulEqSmul, smulEqSmul, smul_comm, eqv _ _ hX, eqv _ _ (hX.permute _), (S.T.eqvIs3 j hj).eqv _ _ i1.1,
    permute_inv_eq, ← shift] at this

include h₀
theorem almostAll_add_eq_gt : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n → ∀ (B : boxAddOne s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), One2 d 𝒮 B G ε' D' → Struct43 d 𝒮 B y R D ε → Eq10 B y G ς e →
    AlmostAll (ε + ε' + ς) fun p => ∃ yo, Struct49 (𝒮 p).T j (ε * s.lam) yo ∧
      Pred38 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.fn65 n C₀ (ex n j)) yo ∧
      dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [leLam2, zMod_one_pow_isUniform n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.eq_gt_and hG.lift).eq_gt_and move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, imp2⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.field67 (one_le12 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.upperEnd_invPow_lam_le_mul_lam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (pred_add_mul_add (𝒮 p) (s.le187 n C₀ _) (s.le187 n C₀ _) B hj.le sh.eqv imp2 lift move).mono
    (by linarith), imp2⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxAddOne s n C₀ j) (G : A.M.F), One2 d 𝒮 B G (s.invPowDefDef a) (s.lam ^ c) →
    ∃ y, Struct43 d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.invPowDefDef b) ∧ Eq10 B y G (s.invPowDefDef b) (3 * (s.invPowDefDef b * s.lam) + 1) := by
  obtain ⟨a₁, x2⟩ := one_one (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, x3⟩ := zero_le_and_struct (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, x2⟩ := x2 c
  obtain ⟨C₂, x3⟩ := x3 c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [leLam2, x2, x3, mul_pow_le_lam 1 (2 * b + 3), mul_lam_pow_le 1 (C₁ + C₂ + 2)]
    with s hs x2 x3 isHomogeneousSubOne2 tendstoAtTop 𝒮 j hj B G hG
  set ε := s.invPowDefDef (b + (2 * b + 3)) with hε
  have hl := hs.zero_lt_lam
  have ht := hs.t
  have hε0 : 0 < ε := hs.zero_lt_invPow _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have h6 : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have h8 : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have h9 : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have le_le : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.invPowDefDef b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) h9
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow_mul_invPow_add_eq_invPow _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.mul_lam_pow_le_lam_pow (show 2 < 3 by omega), hs.one_le_pow_one2 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.pow_add_pow_le3 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.invPowDefDef b ^ 2 = s.invPowDefDef (2 * b) := by rw [Sc.invPowDefDef, Sc.invPowDefDef, ← pow_mul, mul_comm]
  refine (and6 (M := M) (N := fun y => nrm y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.invPowDefDef (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => Struct43 d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (And3 := fun y => Eq10 B y G (s.invPowDefDef b) (3 * (s.invPowDefDef b * s.lam) + 1))
    (by have := hs.zero_lt_invPow (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, struct16 hs hy (le_le i hi).1 (le_le i hi).2.1 (le_le i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.invPowDefDef (2 * b) = s.t ^ 2 := by
      have := hs.pow_mul_invPow_add_eq_invPow (2 * b) 0
      rw [zero_add, Sc.invPowDefDef, Sc.invPowDefDef, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.invPowDefDef, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right h8 (half_pos (mul_pos (hs.zero_lt_invPow (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, x4⟩ := x2 𝒮 j hj B G (one16 hG (hs.invPow_le_invPow (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (zero_le_nrm _) x4 2⟩
  · intro i hi y hy x4
    obtain ⟨hR, hD, he⟩ := le_le i hi
    have h10 : nrm y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' x4 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', x5, move⟩ := x3 𝒮 j hj B G y _ _ _ (one16 hG (hs.invPow_le_invPow (by omega))) hy hR
      (by linarith) (by linarith [hs.mul_invPow_le_one hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.invPowDefDef b * s.lam) ^ 2) with small | field167
    · have : √Ψ ≤ s.invPowDefDef b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.zero_lt_invPow b) hl).le, small⟩
      exact .inl (AlmostAll.mono move (hs.invPow_le_invPow (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', struct16 hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at field167
      linarith [mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]

theorem one_one2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, OmegaImpPredImpAbs d n C₀ j a c → Struct56 d n C₀ j a' C' := by
  obtain ⟨a, EqOneAndEqOne⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', EqOneAndEqOne⟩ := EqOneAndEqOne c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [leLam2, one_invPow_lam_pow h₀ h, EqOneAndEqOne, almostAll_add_eq_gt (d := d) (n := n) h₀, one_le_invPow_mul (a' + 1)]
    with s hs x2 EqOneAndEqOne hper one 𝒮
  obtain ⟨B, G, hG⟩ := x2 𝒮
  obtain ⟨y, hy, move⟩ := EqOneAndEqOne 𝒮 j hj B G (one16 hG (hs.invPow_le_invPow (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.mul_invPow_add_one_le_invPow a') hs.zero_lt_lam.le
  refine ⟨B.field84, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (one16 hG (hs.invPow_le_invPow (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.mul_invPow_add_one_le_invPow a', hs.zero_lt_invPow (a' + 1)]) fun p ⟨yo, sh, hp, imp2⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), imp2.trans (by linarith)⟩⟩

end CoreLib.ModP.PosPath

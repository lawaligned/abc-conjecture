import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.Zero.OneTheoremZero

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2.V.EffectiveForm
  NS393.Zero4.PredImpFintypeMvImpFintypeMv
open CoreLib.ModP (Fbar)

section Main

private theorem andAnd3 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : AndAnd g 𝓜 I) : AndAnd
        g' 𝓜 I := by
  unfold AndAnd NSAddCardAdd.AddCardAdd NatDegreeLeAndBounded2Coeff Bounded2 at *
  obtain ⟨h1, h2, hb1, hb2, ⟨h8, x2⟩, x3, x4⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨h8.trans hg, fun k => ⟨(x2 k).1.trans hg, (x2 k).2.trans hp⟩⟩,
    fun f => ⟨(x3 f).1.trans hg, fun k => ⟨((x3 f).2 k).1.trans hg, ((x3 f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(x4 β).1.trans hg, (x4 β).2.trans hp⟩⟩

private theorem add_pow_le7 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold addPowAdd
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem mul_le_and_mul {a : ℕ} {G G' : ℕ → ℕ} (p3 : Pred28 a G G') {g d E : ℕ}
    (h6 : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := p3.1
  have h8 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (h8 x).trans (add_pow_le7 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (add_pow_le7 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (p3.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have h9 : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have x2 := add_pow_le7 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (h6.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (h6.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem predImp13 : PredImpFintypeMvImpFintypeMv := by
  intro a G G' p3 hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : AndAnd (2 * g) 𝓜 I := andAnd3 (by omega) hV
  obtain ⟨hM, x2, hB⟩ := hV
  unfold NSAddCardAdd.AddCardAdd NatDegreeLeAndBounded2Coeff Bounded2 at hB
  obtain ⟨E, hE, tendstoAtTop⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have h6 : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨h8, hPb⟩ := mul_le_and_mul p3 h6 hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (PredImpFintypeMvImpFintypeMv.zeroDefZero hm1 i) : Alg (Fbar p) fun _ : ι => m + 1) ∈ wtLE p _ _ 1 w :=
    fun i => by
      rw [hw, ← PredImpFintypeMvImpFintypeMv.varWt_zeroDef_eq_div (p := p) hm1 i]
      exact PredImpFintypeMvImpFintypeMv.alg_mem_wtLE _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := x2
  set x3 : Alg (Fbar p) (fun _ : Φ => m + 1) :=
    X (PredImpFintypeMvImpFintypeMv.zeroDefZero hm1 a₁) - X (PredImpFintypeMvImpFintypeMv.zeroDefZero hm1 a₂) with h9
  have h10 : x3 ∈ wtLE p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * x3 ^ (i : ℕ) ∈ wtLE p (fun _ : Φ => m + 1) (Fbar p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine PredImpFintypeMvImpFintypeMv.mem_wtLE_dep ?_ (mul_mem_wtLE_dep_add hP (pow_mem_wtLE_dep h10 i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans h6)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M h11 h14 using fun i : Fin d => tendstoAtTop p c hc (P * x3 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at h14
  obtain ⟨x4, h15⟩ : ∃ x4 : Matrix (Fin d) (Fin d) (Alg (Fbar p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = x4 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [h15] at h11 h14
  let pull : (Alg (Fbar p) fun _ : Fin s => m + 1) →ₐ[Fbar p] Alg (Fbar p) fun _ : Φ => m + 1 :=
    aeval fun u => X (PredImpFintypeMvImpFintypeMv.oneTheoremZero (𝓜.fr 𝓜.root) u)
  have h16 : ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S)
      (Θ : WittVector p S) (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v →
      (∀ Q, ev (Fbar p) _ v (pull Q) = ev (Fbar p) _ T Q) ∧ ev (Fbar p) _ v x3 = Θ.coeff 0 := by
    intro S _ _ T Θ v h17
    have h18 : MemAevalEq I fun g => WittVector.map (algebraMap (Fbar p) S) (c g) :=
      PredImpFintypeMvImpFintypeMv.memAeval_eq_gt2 (WittVector.map (algebraMap (Fbar p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v h18 h17.1 h17.2.1 h17.2.2
    have hK' := hK (WittVector p S) _ T Θ v h18 h17.1 h17.2.1 h17.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (Fbar p) (fun _ : Φ => m + 1) v).comp pull = ev (Fbar p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [eq_one_coeff_one, eq_one_coeff_one]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [h9, map_sub, eq_one_coeff_one, eq_one_coeff_one, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := PredImpFintypeMvImpFintypeMv.fn146 p (m + 1) hm1 c 𝓜.dl with hδ
  have h19 : ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S) (Θ : WittVector p S)
      (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v → IsUnit (ev (Fbar p) _ T δ) := fun S _ _ T Θ v h17 => by
    rw [hδ, PredImpFintypeMvImpFintypeMv.eq_gt_eq_eq]
    exact h17.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases h20 : δ = 0
  · refine ⟨1, PredImpFintypeMvImpFintypeMv.mem_wtLE_dep
      (by positivity) PredImpFintypeMvImpFintypeMv.one_alg_mem_wtLE_zero, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v h17
    have hu := h19 S T Θ v h17
    rw [h20, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := x4.charpoly with hχ
  have h22 : ∀ k, χ.coeff k ∈ wtLE p _ _ 1 ((d : ℝ) * b) :=
    PredImpFintypeMvImpFintypeMv.coeff_mem_wtLE_dep_one_mul x4 (Nat.cast_nonneg _) fun i j => h11 i j
  have h24 : δ ∈ wtLE p _ _ 1 ((g : ℝ) * w) := by
    have h25 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (PredImpFintypeMvImpFintypeMv.zeroDefZero hm1 i)) 𝓜.dl := rfl
    have h := PredImpFintypeMvImpFintypeMv.eval₂_castRingHom_mem_wtLE (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (PredImpFintypeMvImpFintypeMv.zeroDefZero hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact PredImpFintypeMvImpFintypeMv.mem_wtLE_dep hw0 (PredImpFintypeMvImpFintypeMv.alg_dep_mem_wtLE_dep _)
        | inr i => exact hX i
    rw [h25]
    exact PredImpFintypeMvImpFintypeMv.mem_wtLE_dep (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : Alg (Fbar p) fun _ : Fin s => m + 1}, Q ∈ wtLE p _ _ 1 x →
      pull Q ∈ wtLE p (fun _ : Φ => m + 1) (Fbar p) 1 x := fun hQ =>
    PredImpFintypeMvImpFintypeMv.aeval_mem_wtLE_dep_mul _
        (fun u => by rw [← PredImpFintypeMvImpFintypeMv.varWt_oneTheorem_eq_varWt (𝓜.fr 𝓜.root) u]; exact PredImpFintypeMvImpFintypeMv.alg_mem_wtLE _) hQ
  set x5 := pull δ ^ (E * p ^ m) with h26
  have h27 : x5 ∈ wtLE p _ _ 1 ((E : ℝ) * g) := by
    refine PredImpFintypeMvImpFintypeMv.mem_wtLE_dep (le_of_eq ?_) (pow_mem_wtLE_dep (hpd h24) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(x5 * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (x5 * P) ^ k) with hP'
  have h28 : P' ∈ wtLE p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mul_mem_wtLE_dep_add h27 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine PredImpFintypeMvImpFintypeMv.mem_wtLE_dep ?_ (mul_mem_wtLE_dep_add (hpd (h22 (k + 1))) (pow_mem_wtLE_dep (mul_mem_wtLE_dep_add h27 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, PredImpFintypeMvImpFintypeMv.mem_wtLE_dep (by exact_mod_cast h8) (h22 0), P',
    PredImpFintypeMvImpFintypeMv.mem_wtLE_dep (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) h28, ?_, ?_⟩
  · have h29 : x4.det ≠ 0 := by
      obtain ⟨x6, x7, x8, x9, h30, h33⟩ := PredImpFintypeMvImpFintypeMv.isUnit_eq_gt_map_algebraMap_fbar_and 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h20)
      have hpu := h16 _ x6 x7 x8 x9
      have h34 : ∀ i : Fin d, ((field3 (fun g => WittVector.map
          (algebraMap (Fbar p) (AdjoinRoot (PredImpFintypeMvImpFintypeMv.mapAlgebraMap 𝓜 hm1 c))) (c g)) x6 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (Fbar p) _ x8 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (x4 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := h14 i _ x6 x7 x8 x9
        rw [map_mul, map_pow, hpu.2, h33] at h
        simp only [h30] at h
        rw [mul_assoc]
        exact h
      generalize h35 : ((field3 (fun g => WittVector.map
          (algebraMap (Fbar p) (AdjoinRoot (PredImpFintypeMvImpFintypeMv.mapAlgebraMap 𝓜 hm1 c))) (c g)) x6 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (Fbar p) _ x8 P) = filterLeAnd at h34
      have x10 := PredImpFintypeMvImpFintypeMv.mapAlgebra_monic 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' x10).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, PredImpFintypeMvImpFintypeMv.mapAlgebraMap, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' x10).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have h36 : Algebra.leftMulMatrix bs filterLeAnd =
          (x4.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, h34 j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (PredImpFintypeMvImpFintypeMv.mapAlgebraMap 𝓜
            hm1 c))
              (algebraMap _ _ (x4 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (x4 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) filterLeAnd = algebraMap _ (Localization.Away δ) x4.det := by
        rw [Algebra.norm_eq_matrix_det bs, h36, Matrix.det_transpose, RingHom.map_det]
        rfl
      have x11 := PredImpFintypeMvImpFintypeMv.norm_away_ne_zero 𝓜 hm1 c h20 x6 h30 filterLeAnd fun Ω _ _ ψ hinj => by
        have h37 := PredImpFintypeMvImpFintypeMv.isUnit_eq_gt_eq 𝓜 (WittVector.map (ψ : _ →+* Ω)) x9
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (Fbar p) (AdjoinRoot (PredImpFintypeMvImpFintypeMv.mapAlgebraMap 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (Fbar p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at h37
        have hP0 := hgen Ω _ _ _ h37 hinj
        have h1 : ψ (ev (Fbar p) _ x6 δ) =
            ev (Fbar p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (x6 i)) δ :=
          eq_map_ringHom ψ x6 δ
        rw [hδ, PredImpFintypeMvImpFintypeMv.eq_gt_eq_eq, PredImpFintypeMvImpFintypeMv.eq_gt_eq_eq] at h1
        rw [← h35, map_mul, map_pow, h1, eq_map_ringHom]
        have hu := h37.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply x11
      rw [hnorm, h0, map_zero]
    intro h0
    apply h29
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v h17
    obtain ⟨h38, x12⟩ := h16 S T Θ v h17
    have h39 : ev (Fbar p) _ v x5 =
        (field3 (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [h26, map_pow, h38, hδ, PredImpFintypeMvImpFintypeMv.eq_gt_eq_eq]
    have h34 : ∀ i : Fin d, ∑ j, ev (Fbar p) _ T (x4 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((field3 (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (Fbar p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← h14 i S T Θ v h17, map_mul, map_pow, x12]
      ring
    generalize (field3
        (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at h34 h39
    rcases Nat.eq_zero_or_pos d with h40 | x13
    · have h41 : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 h40
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) h17.2.1
      simp only [h41, field8, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have h42 : (x4.map (ev (Fbar p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (Fbar p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact h34 i
    have h43 := PredImpFintypeMvImpFintypeMv.aeval_mulVec_eq_eval _ w' _ h42
      (x4.map (ev (Fbar p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h43
    have h0 := congrFun h43 ⟨0, x13⟩
    have hlt : (χ.map (ev (Fbar p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (Fbar p) _ T (χ.coeff (k + 1)) * (D * ev (Fbar p) _ v P) ^ (k + 1) =
        (D * ev (Fbar p) _ v P) *
          ∑ k ∈ Finset.range d, ev (Fbar p) _ T (χ.coeff (k + 1)) * (D * ev (Fbar p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, h38, h39]
    linear_combination (-1 : S) * h0 - hs

end Main

end ExplicitBounds2.NS393.Zero4

import Arithmetic.ExplicitBounds.Zero.MulOneOptionOne

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NS393.NS23
  NS393.NS23.NSAlgFinEq2 NS393.NS23.NSAlgEqGt
open CoreLib.ModP (Fbar)
open NSAlgFbarEq

private theorem aux137 {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h6⟩, EqOneAndEqOne⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h6 y))
  have fn99 : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le fn99 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := EqOneAndEqOne _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (Fbar p) S]

private theorem fbar_eq_gt_mapAlgebra (T : WittPt p (Fin s) S) (N : Alg (Fbar p) fun _ : Fin s => n) :
    ev (Fbar p) _
        ((fun i => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (T i)) + NS23.NSAlgFinEq2.mapGenPtDef p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (Fbar p) _ (WittPt.map C T + genPt p _ S) N) := by
  have e : (fun i => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (T i)) + NS23.NSAlgFinEq2.mapGenPtDef p
      S s n t =
      WittPt.map (Ideal.Quotient.mkₐ (Fbar p) (NS23.NSAlgFinEq2.spanEqGt p S s n t) :
        (Alg S fun _ : Fin s => n) →+* NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)
            (WittPt.map C T + genPt p _ S) := by
    rw [WittPt.map_add_eq_map]
    congr 1
  rw [e, ← eq_map_ringHom, Ideal.Quotient.mkₐ_eq_mk]

private theorem fbar_map_add_genPt (T : WittPt p (Fin s) S) (N : Alg (Fbar p) fun _ : Fin s => n)
    (J : Mon fun _ : Fin s => n) :
    (ev (Fbar p) _ (WittPt.map C T + genPt p _ S) N).coeff J = ev (Fbar p) _ T (D p _ J N) := by
  classical
  rw [mul_mul (WittPt.map C T) (genPt p _ S) N (s := insert J (field42 p _ (Fbar p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [NS23.NSAlgFinEq2.genPt_eq_map_algebraMap, map_monomial, map_one, NS23.NSAlgFinEq2.map_ringHom_eq,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [NS23.NSAlgFinEq2.genPt_eq_map_algebraMap, map_monomial, map_one, NS23.NSAlgFinEq2.map_ringHom_eq,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem factPrime135 : FactPrimeImpPred := by
  intro clear a G G' x2 fn93 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨eqEq21, hcomp, x3⟩ := hvalid
  obtain ⟨N, x4, hN⟩ := fn93 γ Φ Unit s 𝓜 I g eqEq21 hcomp x3
  refine ⟨n * N * t, aux137 x2 x4, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h6⟩ := hN p (Fbar p) n (t + 1) c hn hc
  have h8 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ (Fbar p) 1 ((N : ℝ) * wdeg p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h9 : ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S)
      (Θ : WittVector p S)
      (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v → ∃ (field60 : WittVector p (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S
          s n t))
        (v' : WittPt p Φ (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)),
        Struct2 𝓜 p c
            ((fun i => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (T i)) + NS23.NSAlgFinEq2.mapGenPtDef
                p S s n t) field60 v' ∧
        ∀ g, NSEq.LtCoeffEq n (v' g) (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g) *
          NS23.NSAlgFinEq2.oneAddMap ρ
              (fun g => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v g))
                  (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) g) := by
    intro S _ _ T Θ v h10
    have hc' : ∀ g, NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (WittVector.map (algebraMap (Fbar p) S) (c
        g)) =
        WittVector.map (algebraMap (Fbar p) (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [NS23.NSAlgFinEq2.mapAlgebraMapVariable, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (Fbar p) S (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)
          _).symm
    have h11 := NS23.NSAlgFinEq2.isUnit6 𝓜 (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t) h10
    simp only [hc'] at h11
    have h14 : ∀ J' : Mon fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ wdeg p 1 J' →
        ev (Fbar p) _ (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [NS23.NSAlgFinEq2.mapGen_eq_map_algebraMap, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h6 (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)
        (fun i => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (T i))
      (NS23.NSAlgFinEq2.mapGenPtDef p S s n t) (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t Θ)
          (fun f => NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t (v f)) h11 h14
  refine ⟨fun J P => fbarMapGenMul p s n ρ J P, fun J tendstoAtTop => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := mem_wtLE_one_mul_add hn h8 J tendstoAtTop hP
    refine mem_wtLE_dep_iff.2 fun b hb => ((mem_wtLE_dep_iff.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, x5⟩ := hP f
    have hY := mulOne_mem_eqCarrier_eq (s := s) hn h8 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((mulOneOptionOne p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        wtLE p _ (Fbar p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                NS23.NSAlgEqGt.pow4 p a →
          ((mulOneOptionOne p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_wtLE_dep_iff.2 fun b hb => ((mem_wtLE_dep_iff.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left tendstoAtTop (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h15, h16⟩ := mem_wtLE_fbar_one clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h15, ?_⟩
    intro S _ _ T Θ v u h10
    obtain ⟨field60, v', x6, hv'⟩ := h9 S T Θ v h10
    have h17 := x5 (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t) _ field60 v'
      (fun j => Units.map (NS23.NSAlgFinEq2.mapAlgebraMapVariable p S s n t :
          WittVector p S →* WittVector p (NS23.NSAlgFinEq2.AlgFinEqGtSpanEq p S s n t)) (u j)) x6
    rw [fbar_eq_mkₐFbarComp_fbar v hv', mulOne_eq_gt_map hn 𝒞 𝓜.inv b E v u hv' f R, mkₐFbarComp_eq_spanEq_map,
      mkₐFbarComp_eq_spanEq_map, ← NS23.NSAlgFinEq2.spanEq_eq_algebraMap_algFin, ← map_mul] at h17
    have hcoeff := NS23.NSAlgFinEq2.coeff_eq_coeff4 h17 tendstoAtTop
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        aevalTower_eq_fbar_aevalTower] at hcoeff
    have hh := (eqEq21 (WittVector p S) _ T Θ v (NS23.NSAlgFinEq2.memAeval_eq_gt _ hc) h10.1 h10.2.1
        h10.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have h18 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (Fbar p) _ v (aevalTowerFbarTheorem p Φ n _) = _
    rw [hcoeff, fn80, h16 S v u, mulOne_add_eq_mulOne, WittVector.mul_coeff_zero, h18]
    linear_combination (-((𝒞.mulOnePow b E v u f).coeff 0 ^ p ^ (n - 1) *
      aevalTowerFbarEq n v (𝒞.elimOneEqGtElim 𝓜.inv v u f)
          ((mulOneOptionOne p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro defVarTDep P P' x7 S _ _ T Θ v h10
    obtain ⟨field60, v', x6, hv'⟩ := h9 S T Θ v h10
    have h := x7 _ _ field60 v' x6
    rw [fbar_eq_mkₐFbarComp_fbar v hv', fbar_eq_mkₐFbarComp_fbar v hv', ← map_mul, fbar_eq_gt_mapAlgebra, mkₐFbarComp_eq_spanEq_map] at h
    have hcoeff := NS23.NSAlgFinEq2.coeff_eq_coeff4 h tendstoAtTop
    rw [fbar_map_add_genPt, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, aevalTower_eq_fbar_aevalTower, aevalTower_eq_fbar_aevalTower]
    rfl

end ExplicitBounds2.NS393.Zero4

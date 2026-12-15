import Arithmetic.ExplicitBounds.Zero.AddMulCompAlgebraEq
import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime2

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
  NS393.Zero4.PredImpLeImpImpFintypeMv
open CoreLib.ModP (Fbar)

private theorem field_eq_gt_alg {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → Fbar p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    field3 (fun g => (C (c₀ g) : Alg (Fbar p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      wtLE p _ (Fbar p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine PredImpLeImpImpFintypeMv.eval₂_castRingHom_mem_totalDegree
    (fun e : ℕ => {Q | Q ∈ wtLE p (fun _ : Fin s => n) (Fbar p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_wtLE_dep_iff.2 fun d hd => (mem_wtLE_dep_iff.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (wtLE p (fun _ : Fin s => n) (Fbar p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : Alg (Fbar p) fun _ : Fin s => n) ∈ wtLE p _ (Fbar p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : Fbar p →+* Alg (Fbar p) fun _ : Fin s => n) m]
    exact PredImpLeImpImpFintypeMv.alg_dep_mem_wtLE_dep _ le_rfl
  · have h := mul_mem_wtLE_dep_add hQ hQ'
    change Q * Q' ∈ wtLE p _ (Fbar p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact PredImpLeImpImpFintypeMv.alg_dep_mem_wtLE_dep _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : Alg (Fbar p) fun _ : Fin s => n) ∈ wtLE p _ (Fbar p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := NSCommRingFin.alg_mem_wtLE p (Fbar p) (η := Fin s) (n := n) ⟨(l, 0), hn⟩
      simpa [varWt] using h

private theorem add_one_pow_le {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold addPowAdd
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem le_pow7 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem add_one_mul_add_one_mul_add {a : ℕ} {G G' : ℕ → ℕ} (hS : Pred28 a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := add_one_pow_le hS.1
  have hmono := hS.1.1
  have fn99 : ∀ b, b ≤ G b := by
    intro b
    have h6 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h6
    omega
  set X := G (g + (2 * g + 1)) with hX
  have h8 : g ≤ X := le_trans (by omega) (fn99 (g + (2 * g + 1)))
  have h9 : c₂ ≤ X := h₂.trans (hmono (by omega))
  have h10 : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have h11 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (h11.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := h10.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := le_pow7 fn99 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem predImp5 : PredImpLeImpImpFintypeMv := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, x2, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have h6 := hB.2.1
  have h8 := hB.2.2.1
  have x3 := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := add_one_mul_add_one_mul_add hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, x4, b₀, e₀, x5⟩ := x2
  by_cases hU : Nontrivial (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v h9 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := PredImpLeImpImpFintypeMv.add_mul_compAlgebra_eq 𝓜 c h9
    exact absurd φ.domain_nontrivial hU
  obtain ⟨x6, zeroSucc_posVariableDefAlg, h10, h11⟩ := PredImpLeImpImpFintypeMv.coeff_zero_eq_root_mapAlgebra_and_isUnit 𝓜 c hM hc
  set x7 := PredImpLeImpImpFintypeMv.eqGtTheorem2 𝓜 c with hTU
  set x8 := PredImpLeImpImpFintypeMv.mapDefFin 𝓜 c with hcU
  set x9 := AdjoinRoot.root (PredImpLeImpImpFintypeMv.mapAlgebraMap 𝓜 c) with hθ₀
  set D := field3 x8 x7 𝓜.dl with h14
  have hD : IsUnit D := h11.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c))
  set u : PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c := ↑hD0.unit⁻¹ with x10
  have h15 : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p x9) x7 with hx
  set y : Option (Option (Fin s)) → WittVector p (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h16, h17, hsub⟩ := NSCommRingFin.factPrime114 p (Fbar p) n _
      (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) y
  have hTy' : ∀ l, NSCommRingFin.LtCoeffMem p (Fbar p) n y 1 (x7 l) := fun l =>
    NSCommRingFin.ltCoeff_one (Fbar p) n y (some (some l))
  have l2 : NSCommRingFin.LtCoeffMem p (Fbar p) n y 1 (WittVector.teichmuller p x9) :=
    NSCommRingFin.ltCoeff_one (Fbar p) n y (some none)
  have l3 : NSCommRingFin.LtCoeffMem p (Fbar p) n y 1 (WittVector.teichmuller p u) :=
    NSCommRingFin.ltCoeff_one (Fbar p) n y none
  have l4 : NSCommRingFin.LtCoeffMem p (Fbar p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p x9) := by
    rw [Nat.cast_one]; exact l2
  have huy : NSCommRingFin.LtCoeffMem p (Fbar p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact l3
  have h18 : ∀ i, NSCommRingFin.LtCoeffMem p (Fbar p) n y 1 (x8 i) := fun i => by
    have h := PredImpLeImpImpFintypeMv.ltCoeff_map_algebraMap (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h19 : ∀ l, NSCommRingFin.LtCoeffMem p (Fbar p) n x 1 (x7 l) := fun l =>
    NSCommRingFin.ltCoeff_one (Fbar p) n x (some l)
  have hcx : ∀ i, NSCommRingFin.LtCoeffMem p (Fbar p) n x 1 (x8 i) := fun i => by
    have h := PredImpLeImpImpFintypeMv.ltCoeff_map_algebraMap (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h20 : ∀ m : ℤ, NSCommRingFin.LtCoeffMem p (Fbar p) n y g (m : WittVector p
      (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)) := fun m =>
    PredImpLeImpImpFintypeMv.ltCoeff2 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set x11 := 𝓜.W.map (field3 x8 x7) with h22
  have h24 : x11.natDegree ≤ g := Polynomial.natDegree_map_le.trans h8.1
  have h25 : ∀ k, NSCommRingFin.LtCoeffMem p (Fbar p) n y ((2 * g + 1 : ℕ) : ℝ) (x11.coeff k) :=
      fun k => by
    rw [h22, Polynomial.coeff_map]
    exact PredImpLeImpImpFintypeMv.ltCoeff2 (PredImpLeImpImpFintypeMv.ltCoeff_field y x8 x7 h18 hTy' _ (h8.2
        k).1) (by omega)
  have h26 : x11.eval x6 = 0 := by rw [h22, Polynomial.eval_map]; exact h11.2.1
  have m2 : MemAevalEq I x8 := PredImpLeImpImpFintypeMv.memAeval_comp (WittVector.map (algebraMap
      (Fbar p) (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c))) hc
  obtain ⟨-, -, h27⟩ := x5 (WittVector p (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)) x8 x7 x6 zeroSucc_posVariableDefAlg m2 h11.1
      h11.2.1 h11.2.2
  have h28 : (zeroSucc_posVariableDefAlg e₀).coeff 0 * ((Polynomial.derivative x11).eval x6).coeff 0 = 1 := by
    rw [h22, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (zeroSucc_posVariableDefAlg e₀ * field8 x8 x7 x6 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h27, WittVector.one_coeff_zero]
  have h29 : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (field8 x8 x7 x6 a').coeff 0 = (field8 x8 x7
          (WittVector.teichmuller p x9) a').coeff 0 := by
    intro a'
    have e1 := PredImpLeImpImpFintypeMv.field_eq_field_comp WittVector.constantCoeff x8 x7 x6 a'
    have e2 := PredImpLeImpImpFintypeMv.field_eq_field_comp WittVector.constantCoeff x8 x7 (WittVector.teichmuller
        p x9) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h10, WittVector.teichmuller_coeff_zero]
  have h30 : (zeroSucc_posVariableDefAlg e₀).coeff 0 =
      u * (field8 x8 x7 (WittVector.teichmuller p x9) (𝓜.el e₀)).coeff 0 := by
    rw [← h29, ← h11.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h15, one_mul]
  have l5 : NSCommRingFin.LtCoeffMem p (Fbar p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((zeroSucc_posVariableDefAlg e₀).coeff 0)) := by
    rw [h30, map_mul]
    have hz := PredImpLeImpImpFintypeMv.ltCoeff_teichmuller_coeff_zero2 (PredImpLeImpImpFintypeMv.ltCoeff_add_mul_field y x8 x7 h18
        hTy' (𝓜.el e₀) (x3 e₀) l4)
    exact PredImpLeImpImpFintypeMv.ltCoeff2 (h17 _ _ _ _ huy hz) (by omega)
  have l6 : NSCommRingFin.LtCoeffMem p (Fbar p) n y c₁ x6 :=
    hR₁ p (Fbar p) _ (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) y x11 x6 ((zeroSucc_posVariableDefAlg e₀).coeff 0) h24 h25 h26 h28
      (by rw [h10]; exact PredImpLeImpImpFintypeMv.ltCoeff2 l4 (by omega)) l5
  set x12 : WittVector p (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) := ↑hD.unit⁻¹ with x13
  have h33 : D * x12 = 1 := hD.mul_val_inv
  have h34 : x12.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h15, ← WittVector.mul_coeff_zero, h33, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c)) := Polynomial.C D * Polynomial.X
      - 1 with hq
  have h35 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have h36 : ∀ k, NSCommRingFin.LtCoeffMem p (Fbar p) n y g (q.coeff k) := by
    intro k
    have l7 : NSCommRingFin.LtCoeffMem p (Fbar p) n y g D := PredImpLeImpImpFintypeMv.ltCoeff_field y x8 x7 h18
        hTy' _ h6.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : NSCommRingFin.LtCoeffMem p (Fbar p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact l7
      · simpa using h20 0
    have hB' : NSCommRingFin.LtCoeffMem p (Fbar p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h20 1
      · simpa using h20 0
    exact (h16 g _ _ hA' (h16 g _ _ hB' hB').2).1
  have h37 : q.eval x12 = 0 := by simp [hq, h33]
  have h38 : u * ((Polynomial.derivative q).eval x12).coeff 0 = 1 := by
    simp [hq, mul_comm u, h15]
  have l8 : NSCommRingFin.LtCoeffMem p (Fbar p) n y c₂ x12 :=
    hR₂ p (Fbar p) _ (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) y q x12 u h35 h36 h37 h38
      (by rw [h34]; exact PredImpLeImpImpFintypeMv.ltCoeff2 huy hg1)
          (PredImpLeImpImpFintypeMv.ltCoeff2 huy hg1)
  have hvy : ∀ f, NSCommRingFin.LtCoeffMem p (Fbar p) n y (c₂ + (g + g * c₁) : ℕ) (zeroSucc_posVariableDefAlg f) := by
    intro f
    have e : zeroSucc_posVariableDefAlg f = x12 * field8 x8 x7 x6 (𝓜.el f) := by
      rw [← h11.2.2 f, ← mul_assoc, mul_comm x12, h33, one_mul]
    rw [e]
    exact h17 _ _ _ _ l8 (PredImpLeImpImpFintypeMv.ltCoeff_add_mul_field y x8 x7 h18 hTy' (𝓜.el f) (x3 f)
        l6)
  have h39 : ev (Fbar p) _ zeroSucc_posVariableDefAlg P ∈ NSCommRingFin.wtLEEqGt p (Fbar p) n y (((c₂ + (g + g * c₁)) * g : ℕ) :
      ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ zeroSucc_posVariableDefAlg _ g hvy ⟨P, hP, rfl⟩
  have l9 : NSCommRingFin.LtCoeffMem p (Fbar p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    PredImpLeImpImpFintypeMv.ltCoeff_teichmuller_coeff_zero2 (PredImpLeImpImpFintypeMv.ltCoeff_field x x8 x7 hcx h19 _ h6.1)
  have x14 := NSCommRingFin.factPrime36 p (Fbar p) n (Option (Fin s)) (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) x
      (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h15 l9 _ h39
  set ω : Fin 𝓜.W.natDegree → Alg (Fbar p) (fun _ : Fin s => n) := fun k =>
    field3 (fun g => (C ((c g).coeff 0) : Alg (Fbar p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : Alg (Fbar p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have h40 : ∀ k, ω k ∈ wtLE p _ (Fbar p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_wtLE_dep_iff.2 fun d hd => (mem_wtLE_dep_iff.1 (field_eq_gt_alg hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h8.2 k).1) hq'
  have h41 : ∀ k : ℕ, ev (Fbar p) _ x7 (field3
      (fun g => (C ((c g).coeff 0) : Alg (Fbar p) fun _ : Fin s => n))
        (fun l => (X ⟨(l, 0), hn⟩ : Alg (Fbar p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
            field3 (PredImpLeImpImpFintypeMv.compAlgebraMapDefMapDefImp 𝓜 c ∘ PredImpLeImpImpFintypeMv.coeffZeroDefFactPrime c)
                (PredImpLeImpImpFintypeMv.compAlgebraMapDefMapDefImp 𝓜 c ∘ PredImpLeImpImpFintypeMv.zeroDefEqField p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, PredImpLeImpImpFintypeMv.field_eq_field_eq]
    have e1 : ((ev (Fbar p)
        (fun _ : Fin s => n) x7 : Alg (Fbar p) (fun _ : Fin s => n) →+* PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : Alg (Fbar p) fun _ : Fin s => n)) =
            PredImpLeImpImpFintypeMv.compAlgebraMapDefMapDefImp 𝓜 c ∘ PredImpLeImpImpFintypeMv.coeffZeroDefFactPrime c := by
      funext i; simp [PredImpLeImpImpFintypeMv.coeffZeroDefFactPrime, PredImpLeImpImpFintypeMv.compAlgebra_eq_algebraMap_fbar]
    have e2 : ((ev (Fbar p)
        (fun _ : Fin s => n) x7 : Alg (Fbar p) (fun _ : Fin s => n) →+* PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : Alg (Fbar p) fun _ : Fin s => n)) =
            PredImpLeImpImpFintypeMv.compAlgebraMapDefMapDefImp 𝓜 c ∘ PredImpLeImpImpFintypeMv.zeroDefEqField p s := by
      funext l
      simp [ev, x7, PredImpLeImpImpFintypeMv.eqGtTheorem2, PredImpLeImpImpFintypeMv.zeroDefEqField]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : x9 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (Fbar p) _ x7 (ω k) * x9 ^ (k : ℕ) := by
    have h0 := PredImpLeImpImpFintypeMv.field_compAlgebra_comp_coeffZero_compAlgebra 𝓜 c
    rw [field8, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h41]
    rw [← Finset.sum_range
        (fun k => field3 (PredImpLeImpImpFintypeMv.compAlgebraMapDefMapDefImp 𝓜 c ∘ PredImpLeImpImpFintypeMv.coeffZeroDefFactPrime c)
            (PredImpLeImpImpFintypeMv.compAlgebraMapDefMapDefImp 𝓜 c ∘ PredImpLeImpImpFintypeMv.zeroDefEqField p s)
      (𝓜.W.coeff k) * x9 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, x15⟩ := PredImpLeImpImpFintypeMv.mem_absExists_add_one ω h40 hθ x14
  refine ⟨A, fun j => mem_wtLE_dep_iff.2 fun d hd => (mem_wtLE_dep_iff.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v h9 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := PredImpLeImpImpFintypeMv.charP2 (algebraMap (Fbar p) S)
  obtain ⟨φ, hφ, h42⟩ := PredImpLeImpImpFintypeMv.add_mul_compAlgebra_eq 𝓜 c h9
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (Fbar p) S) (c g) with x16
  have hf : ∀ k, φ (algebraMap (Fbar p) (PredImpLeImpImpFintypeMv.AdjoinRootMapAlgebraDefCompAlgebraPred 𝓜 c) k) = algebraMap (Fbar p) S k :=
      fun k => by
    rw [← PredImpLeImpImpFintypeMv.compAlgebra_eq_algebraMap_fbar, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ x8 = cS := by
    funext g; ext j; simp [x8, PredImpLeImpImpFintypeMv.mapDefFin, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ x7 = T := by
    funext i; ext j; simp [x7, PredImpLeImpImpFintypeMv.eqGtTheorem2, WittVector.map_coeff, hφ]
  have hS2 := PredImpLeImpImpFintypeMv.isUnit_comp 𝓜 (WittVector.map φ) h11
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ x6 = Θ := by
    refine PredImpLeImpImpFintypeMv.eq102 (𝓜.W.map (field3 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact h9.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h10, h42]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have m3 : MemAevalEq I cS := PredImpLeImpImpFintypeMv.memAeval_comp (WittVector.map
          (algebraMap (Fbar p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v m3 h9.1 h9.2.1 h9.2.2).1).map
        WittVector.constantCoeff
  have fn94 : (fun f => WittVector.map φ (zeroSucc_posVariableDefAlg f)) = v := by
    funext f
    apply h9.1.mul_left_cancel
    rw [h9.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (field3 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, h14, PredImpLeImpImpFintypeMv.field_eq_field_eq, hP', hC]
  have key := congrArg φ x15
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h42, ← PredImpLeImpImpFintypeMv.map_eq3 φ hf zeroSucc_posVariableDefAlg P, fn94] at key
  simp only [← PredImpLeImpImpFintypeMv.map_eq3 φ hf x7, show
      (fun l => WittVector.map φ (x7 l)) = T from hC] at key
  exact key

end ExplicitBounds2.NS393.Zero4

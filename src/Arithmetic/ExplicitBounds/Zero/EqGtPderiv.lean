import Arithmetic.ExplicitBounds.Zero.VarTEqGt
import Arithmetic.ExplicitBounds.NSEqGtLt.TranslateCoeffEqLe
import Arithmetic.ExplicitBounds.LeCoeffMem.LeCoeffMem
import Arithmetic.ExplicitBounds.EvalCoeffAddOne

section

noncomputable section

namespace ExplicitBounds2.NS393.Zero4.NSAdjugateTotalDegree

open MvPolynomial NSAux32 CoreLib.JetTheory.Jet NS393.NS36
  NS393.NS36.NSEqGtLt

section CombFintypeImp

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def eqGtPderiv (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def ltZeroDefEqGtImp (m k : ℕ) (l : Fin s) : NSEq.mvPolynomialFinDef F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def eqGtAlgebraMapMvPolynomial (m : ℕ) (e : ℕ → Fin s → NSEq.mvPolynomialFinDef F s m) (l : Fin s) : WittVector p
    (NSEq.mvPolynomialFinDef F s m) :=
  NSEq.eqGtAbs p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def algebraMapEqGtDet (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (eqGtPderiv p f).det)⁻¹ * algebraMap _ F ((eqGtPderiv p f).adjugate i l)) ^ p ^ (k + 1)

def sumAlgebraMapMul (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → NSEq.mvPolynomialFinDef F s m) (k : ℕ) (i : Fin s) : NSEq.mvPolynomialFinDef F
        s m :=
  ∑ l, C (algebraMapEqGtDet p f k i l) * (ltZeroDefEqGtImp m k l -
    (eval₂ (fn274 p K (NSEq.mvPolynomialFinDef F s m))
        (fun l' => Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m e l')) (f l)).coeff (k + 1))

def eqGtOmitFact (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    NSEq.mvPolynomialFinDef F s m :=
  NS36.NSEqGtLt.eqGtLtZeroTermination_by (sumAlgebraMapMul p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem translate_eqGt_eq_translate (m : ℕ) {e e' : ℕ → Fin s → NSEq.mvPolynomialFinDef F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m e l) = Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [NS36.NSEqGtLt.translate_coeff_eq_le, NS36.NSEqGtLt.translate_coeff_eq_le]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem eqGt_eq_sumAlgebra_eqGt (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    eqGtOmitFact (F := F) p f m k = sumAlgebraMapMul p f m (eqGtOmitFact p f m) k := by
  unfold eqGtOmitFact
  refine NS36.NSEqGtLt.eqGt_eq_eqGt3 _ (fun e e' k h => ?_) k
  unfold sumAlgebraMapMul
  have ht : (fun l' => Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m e l')) =
      fun l' => Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m e' l') :=
    funext (translate_eqGt_eq_translate p m h)
  rw [ht]

omit [CharP K p] in
theorem eval₂_coeff_add_one_mem_mul_pow {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : RFiltration S)
    (h6 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (h10 : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (fn274 p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : RFiltration (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ LeCoeffMem p Ψ a γ (j + 1) w := fun a =>
    ⟨eqCarrierEq4 p h6 a (j + 1), monotone_eqCarrier h6, fun _ _ => mem_eqCarrier_iff_leCoeff h6⟩
  obtain ⟨Ψ₁, h11, h14⟩ := ball α
  obtain ⟨x3, x4, x5⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h15 : ∀ (γ : ℤ) w, LeCoeffMemMulPow Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (h14 γ w).2 (LeCoeffMem.leCoeff2 h6 h)
  have h16 : ∀ (γ : ℤ) w, LeCoeffMemMulPow Ψ γ (j + 1) w → w ∈ x3.F γ :=
    fun γ w h => (x5 γ w).2 (LeCoeffMem.leCoeff2 h6 h)
  have shift : ∀ (γ : ℤ) w, LeCoeffMemMulPow Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h14 _ w).2 (LeCoeffMem.leCoeff_sub h6 h h0)
  have h17 : ∀ (γ : ℤ) w, w ∈ x3.F γ → LeCoeffMemMulPow Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (x5 γ w).1 h k hk
  have h18 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → LeCoeffMemMulPow Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, LeCoeffMemMulPow Ψ 0 (j + 1) (fn274 p K S r) := by
    intro r k _
    rw [zero_mul, fn274, WittVector.map_coeff]
    exact hc _
  set c := fn274 p K S with x6
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => h15 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ x3.F 0 := fun r => h16 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have h19 : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h15 _ _ (h18 _ _ (h10 o))
  have ha₀ : ∀ o, a o ∈ x3.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h16 _ _ (h18 _ _ (h10 o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (h14 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with x2
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, h20⟩ := eval₂_mem_mul_and c Ψ₁ κ β g a h P h11 hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have h22 : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ x3.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (eval₂_mem_mul_and c x3 κ 0 g a 0 Q
      x4 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, h24⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h25 : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (NS36.NSEqGtLt.pderiv_totalDegree_le_totalDegree o P).trans hP
  have h26 : ∀ o, LeCoeffMemMulPow Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h24]; exact h18 _ _ (by simpa using h17 _ _ (h22 _ (h25 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h17 _ _ (sub_mem (h22 _ (h25 o)) (h16 _ _ (h26 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, h24]
    exact sub_eq_zero.2 rfl
  obtain ⟨fn256, hp1, hp2, hp3, h27⟩ : ∃ fn256 : Bool × Option (Fin s) → WittVector p S,
      fn256 (false, none) = eval₂ c a P ∧
      fn256 (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, fn256 (false, some o) = tt o * h o) ∧
      (∀ o, fn256 (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, fn256 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun x7 => fn256 (true, x7)),
      Fintype.sum_option (fun x7 => fn256 (false, x7)), hp1, hp2]
    simp only [hp3, h27]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have h28 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have h29 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      ExplicitBounds2.LeCoeffMem p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (fn256 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h14 _ _).1 hPa
    · rw [hp3]
      exact (h14 _ _).1 (h11 (by linarith) (Ψ₁.mul (h15 _ _ (h26 o)) (hh₁ o)))
    · rw [hp2]; exact (h14 _ _).1 (h11 (by linarith) h20)
    · rw [h27]; exact (h14 _ _).1 (h11 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have x8 := LeCoeffMem.sum_mem_coeff_sub h6 Finset.univ fn256 hball le_rfl
  have fn162 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact h6 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((h14 γ w).1 hw (j + 1) le_rfl)
  have h30 : ∀ x, (fn256 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := h17 _ _ (h22 P hP) (j + 1) le_rfl
      exact h6 (mul_le_mul_of_nonneg_right (by rw [h28]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, h24, NSAux32.teichmuller_mul_coeff_eq_pow_mul_coeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact fn162 _ _ h20 (by push_cast at h3 ⊢; linarith)
    · rw [h27]; exact fn162 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have x9 : (∑ x, fn256 x).coeff (j + 1) - ∑ x, (fn256 x).coeff (j + 1) +
      ∑ x, (fn256 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (h6 hle x8) (sum_mem fun x _ => h30 x)
  rw [sub_add_cancel] at x9
  rw [show b = a + h from funext h19, hsum]
  exact x9

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem eqGt_mem_mul_add (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (NSEq.mvPolynomialFinDef F s m) p] (Ψ : RFiltration
        (NSEq.mvPolynomialFinDef F s m))
    (h6 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (NSEq.mvPolynomialFinDef F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (algebraMapEqGtDet p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → ltZeroDefEqGtImp m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, eqGtOmitFact p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have h10 : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have h11 : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have x2 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [eqGt_eq_sumAlgebra_eqGt, sumAlgebraMapMul]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine eval₂_coeff_add_one_mem_mul_pow p Ψ h6 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [NS36.NSEqGtLt.translate_coeff_eq_le, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [NS36.NSEqGtLt.translate_coeff_eq_le, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h14 : n' < m := by omega
    have e : (eqGtAlgebraMapMvPolynomial (K := K) p m (eqGtOmitFact (F := F) p f m) l').coeff (n' + 1) =
        eqGtOmitFact (F := F) p f m n' l' := by
      change (if h : n' < m then eqGtOmitFact p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [h14, dite_true]
    rw [e]
    convert ih n' (by omega) h14 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [NS36.NSEqGtLt.translate_coeff_eq_le, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end CombFintypeImp

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem eval₂HomMapAlgebraMap_coeff_zero_eq_aeval_eq_gt {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (NSEq.eval₂HomMapAlgebraMap p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem map_eval₂HomMapAlgebraMap_eq {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (NSEq.eval₂HomMapAlgebraMap p K x P) =
      NSEq.eval₂HomMapAlgebraMap p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem sum_inv_mul_pow {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (h8 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, h8, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem eval₂_fin_eq_gt (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (f3 : F →+* L) (x : Fin s → WittVector p L)
    (h9 : ∀ a : MvPolynomial (Fin s) K, f3 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (eqGtPderiv p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ f3
        (fun v : Fin s × Fin m => (NSEq.eval₂HomMapAlgebraMap p K x (f v.1)).coeff (v.2 + 1))
      (eqGtOmitFact (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (NSEq.eval₂HomMapAlgebraMap p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : NSEq.mvPolynomialFinDef F s m →+* L := eval₂Hom f3 y with hφ
  have h10 : ∀ Q, eval₂ f3 y Q = φ Q := fun Q => rfl
  have h11 : ∀ r, φ (C r) = f3 r := fun r => eval₂_C _ _ _
  have h14 : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have h15 : ∀ r : K, f3 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, h9,
      MvPolynomial.algebraMap_eq, aeval_C]
  have h16 : ∀ w : WittVector p K, WittVector.map φ (fn274 p K (NSEq.mvPolynomialFinDef F s m) w) =
      fn274 p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [fn274, fn274, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h11, h15]
  set x3 : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with x4
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [h10]
  have h17 : ∀ l', Eq2.translate k (x l') =
      WittVector.map φ (Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m (eqGtOmitFact (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, NS36.NSEqGtLt.translate_coeff_eq_le, NS36.NSEqGtLt.translate_coeff_eq_le]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [h11, h9, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then eqGtOmitFact (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← h10, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := eval₂_coeff_add_one p (fn274 p K L) x
  have h18 : ∀ l, φ ((eval₂ (fn274 p K (NSEq.mvPolynomialFinDef F s m))
      (fun l' => Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m (eqGtOmitFact (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (fn274 p K L) (fun l' => Eq2.translate k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext h16
    · funext l'
      exact (h17 l').symm
  have tendstoAtTop : ∀ l l', (eval₂ (fn274 p K L) x (pderiv l' (f l))).coeff 0 = x3 (eqGtPderiv p f l l') :=
    fun l l' => eval₂HomMapAlgebraMap_coeff_zero_eq_aeval_eq_gt p x _
  have h19 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (fn274 p K L) (fun l' => Eq2.translate k (x l')) (f l)).coeff (k + 1) =
      ∑ l', x3 (eqGtPderiv p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [tendstoAtTop] at h
    change (eval₂ (fn274 p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have h8 : ((eqGtPderiv p f).adjugate.map x3) * ((eqGtPderiv p f).map x3) = x3 (eqGtPderiv p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix x3) (Matrix.adjugate_mul (eqGtPderiv p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [eqGt_eq_sumAlgebra_eqGt, sumAlgebraMapMul, map_sum]
  have arg18 : ∀ l, φ (C (algebraMapEqGtDet p f k i l) * (ltZeroDefEqGtImp m k l -
      (eval₂ (fn274 p K (NSEq.mvPolynomialFinDef F s m))
        (fun l' => Eq2.translate k (eqGtAlgebraMapMvPolynomial (K := K) p m (eqGtOmitFact (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((x3 (eqGtPderiv p f).det)⁻¹ * ((eqGtPderiv p f).adjugate.map x3) i l) ^ p ^ (k + 1) *
        ∑ l', ((eqGtPderiv p f).map x3) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, h18, h11, ltZeroDefEqGtImp]
    simp only [hk, ↓reduceDIte]
    rw [h14, h19, algebraMapEqGtDet, map_pow, map_mul, map_inv₀, h9, h9]
    rfl
  simp only [arg18]
  exact sum_inv_mul_pow p (k + 1) _ hΔ _ _ h8 _ i

def eqGtTheorem (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem letI2 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (eqGtPderiv p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((NSEq.eval₂HomMapAlgebraMap p K (eqGtTheorem p s) (f v.1)).coeff (v.2 + 1)))
        (eqGtOmitFact (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have h10 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp h10
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let f3 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (eqGtTheorem p s l)
  have hx0 : ∀ l, (f3 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [f3, eqGtTheorem, WittVector.map_coeff]
  have h11 : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (f3 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have h9 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (f3 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, h11]
    rfl
  have h14 : aeval (fun l => (f3 l).coeff 0) (eqGtPderiv p f).det ≠ 0 := by
    rw [← h9]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((NSEq.eval₂HomMapAlgebraMap p K (eqGtTheorem p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (NSEq.eval₂HomMapAlgebraMap p K f3 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (NSEq.eval₂HomMapAlgebraMap p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (eqGtTheorem p s l)) (f v.1)).coeff _
    rw [← map_eval₂HomMapAlgebraMap_eq, WittVector.map_coeff]
    rfl
  rw [hy, eval₂_fin_eq_gt p f _ f3 h9 h14 m k hk i]
  change (WittVector.map (algebraMap U L) (eqGtTheorem p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end ExplicitBounds2.NS393.Zero4.NSAdjugateTotalDegree

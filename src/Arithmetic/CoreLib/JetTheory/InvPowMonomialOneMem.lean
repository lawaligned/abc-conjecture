module
public import Arithmetic.CoreLib.JetTheory.ConstDep
public import Arithmetic.CoreLib.JetTheory.OneVariableImp

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq30
open MvPolynomial NSAux32

section imp2
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {m : ℕ} {a a' b b' : WittVector p S}

structure Eq7 (Φ : NSAux32.RFiltration S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : LeCoeffMemMulPow Φ 0 m b
  diff : LeCoeffMemMulPow Φ (-1) m (a - b)

theorem Eq7.left (hm : Monotone Φ.F) (h : Eq7 Φ m a b) : LeCoeffMemMulPow Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem Eq7.aux36 (h : Eq7 Φ m a b) (h' : Eq7 Φ m a' b') : Eq7 Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.sub6, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.sub6

theorem Eq7.mul (hm : Monotone Φ.F) (h : Eq7 Φ m a b) (h' : Eq7 Φ m a' b') : Eq7 Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).aux409 (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).aux409 (by simp)).add ((h.base.mul h'.diff).aux409 (by simp))

theorem Eq7.pow (hm : Monotone Φ.F) (h : Eq7 Φ m a b) (e : ℕ) : Eq7 Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using LeCoeffMemMulPow.one_one, by simpa using LeCoeffMemMulPow.trivObj⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end imp2

def aux19 (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def field15 : Fin 2 → Fin 7 := ![0, 1]

theorem aux_ne (v k : Fin 3) : aux19 v k ≠ 6 := by revert v k; decide
theorem field_ne (k : Fin 2) : field15 k ≠ 6 := by revert k; decide
theorem aux_mem_oneOne (v k : Fin 3) : aux19 v k ∈ one_one := by revert v k; decide
theorem field_mem_oneOne (k : Fin 2) : field15 k ∈ one_one := by revert k; decide

theorem eqOne_eq {n : ℕ} {l : Fin 7} (h : l ≠ 6) : eqOneDef n l = n := ite_eq_right h
theorem eqOne_add_one_le (m : ℕ) (l : Fin 7) : eqOneDef (m + 1) l ≤ m + 1 := by unfold eqOneDef; split_ifs <;> omega
theorem constDep_eq_eqOne_aux (n : ℕ) (v k : Fin 3) : constDep 3 n k = eqOneDef n (aux19 v k) := (eqOne_eq (aux_ne v k)).symm
theorem constDep_eq_eqOne_field (n : ℕ) (k : Fin 2) : constDep 2 n k = eqOneDef n (field15 k) := (eqOne_eq (field_ne k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def sigEqGt (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (aux19 v i)) (field15 k)

theorem sig_eq_sig (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (field15 k)) = sig v e (fun i => f (z i)) (field15 k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, field15]

theorem sigEq_eq_sigEq_eq (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (sigEqGt v e w k) = sigEqGt v e (fun l => f (w l)) k :=
  sig_eq_sig v e f _ k

theorem sigEq_sig_eq_sig (z : Fin 3 → A) (k : Fin 2) : sigEqGt v e (sig v e z) k = sig v e z (field15 k) := by
  have : (fun i => sig v e z (aux19 v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [sigEqGt, this]
end ring

section unit2
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : NSAux32.RFiltration S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem leCoeff_add_one_sig (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, LeCoeffMemMulPow Φ 1 m (z i)) (k : Fin 2) :
    LeCoeffMemMulPow Φ (e + 1 : ℕ) m (sig v e z (field15 k)) := by
  have h0 : LeCoeffMemMulPow Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : LeCoeffMemMulPow Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).aux409 (by simp)
  have h2 : LeCoeffMemMulPow Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.sub6
  fin_cases v <;> fin_cases k <;> assumption

theorem sig_field_sig_field (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, Eq7 Φ m (z i) (z' i)) (k : Fin 2) :
    Eq7 Φ m (sig v e z (field15 k)) (sig v e z' (field15 k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.aux36 h0
  fin_cases v <;> fin_cases k <;> assumption
end unit2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def invPow : WittPt p (Fin 2) (Alg K (eqOneDef (m + 1))) :=
  fun k => genPt p (eqOneDef (m + 1)) K (field15 k) - sigEqGt v e (genPt p (eqOneDef (m + 1)) K) k

variable (K m) in
def one11 : Alg K (constDep 3 (m + 1)) →ₐ[K] Alg K (eqOneDef (m + 1)) := rename (oneVariableImp (aux19 v) (constDep_eq_eqOne_aux (m + 1) v))

theorem one_sigGen_eq_sigEq (Q : Alg K (constDep 2 (m + 1))) :
    one11 K m v (ev K _ (sigGenPtConstDep p K m v e) Q) = ev K _ (sigEqGt v e (genPt p (eqOneDef (m + 1)) K)) Q := by
  rw [eq_map_ringHom]
  congr 2
  funext k
  have hx : sigGenPtConstDep p K m v e k = sig v e (genPt p (constDep 3 (m + 1)) K) (field15 k) := by fin_cases k <;> rfl
  rw [WittPt.map, hx, sig_eq_sig, sigEqGt]
  congr 1
  funext i
  exact map_rename_oneVariable_alg (constDep_eq_eqOne_aux (m + 1) v) i

theorem leCoeff6 {l : Fin 7} (hl : l ≠ 6) :
    LeCoeffMemMulPow (eq59 p (eqOneDef (m + 1)) K (m + 1) Finset.univ) 1 m (genPt p (eqOneDef (m + 1)) K l) := by
  simpa [eqOne_eq hl] using leCoeff_dep_mem_pow (p := p) (dep := eqOneDef (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem leCoeff_eqOne_add_one_add_one_univ (k : Fin 2) : LeCoeffMemMulPow (eq59 p (eqOneDef (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (sigEqGt v e (genPt p (eqOneDef (m + 1)) K) k) :=
  leCoeff_add_one_sig v e monotone17 (fun i => leCoeff6 (aux_ne v i)) k

theorem leCoeff_eqOne_add_one (k : Fin 2) :
    LeCoeffMemMulPow (eq59 p (eqOneDef (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (invPow p K m v e k) := by
  rw [invPow, sub_eq_add_neg]
  exact ((leCoeff6 (field_ne k)).mono monotone17 (by omega)).add (leCoeff_eqOne_add_one_add_one_univ v e k).sub6

theorem eqEq_eqOne_add_one (y : WittPt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ one_one) :
    Eq7 (eqEqCarrierVarT (eqOneDef (m + 1)) K (m + 1) one_one y) m (genPt p (eqOneDef (m + 1)) K l)
      (WittPt.map (C : K →+* Alg K (eqOneDef (m + 1))) y l) := by
  refine ⟨LeCoeffMemMulPow.fn274 (algebraMap_alg_dep_mem_eqEq_dep_zero y) (y l), ?_⟩
  simpa [eqOne_eq hl, hl'] using leCoeff_eqEq_dep_mem (dep := eqOneDef (m + 1)) (n := m + 1) one_one y l (m := m)
    (by rw [eqOne_eq hl]; omega)

theorem leCoeff_eqEq_eqOne_add (z : Fin 3 → ℤ) (k : Fin 2) :
    LeCoeffMemMulPow (eqEqCarrierVarT (eqOneDef (m + 1)) K (m + 1) one_one (intPt p K (sig v e z))) (-1) m (invPow p K m v e k) := by
  set y := intPt p K (sig v e z) with hy
  have h1 := eqEq_eqOne_add_one (m := m) y (field_ne k) (field_mem_oneOne k)
  have h2 := sig_field_sig_field v e (monotone_eqEq_dep y) (fun i => eqEq_eqOne_add_one (m := m) y (aux_ne v i) (aux_mem_oneOne v i)) k
  have h3 := (h1.aux36 h2).diff
  have h4 : sigEqGt v e (WittPt.map (C : K →+* Alg K (eqOneDef (m + 1))) y) k = WittPt.map (C : K →+* Alg K (eqOneDef (m + 1))) y (field15 k) := by
    rw [hy, WittPt.map_intPt_eq_intPt]
    have := sigEq_eq_sigEq_eq v e (Int.castRingHom (WittVector p (Alg K (eqOneDef (m + 1))))) (sig v e z) k
    rw [sigEq_sig_eq_sig] at this
    exact this.symm
  rw [sigEqGt] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem eq_gt_genPt_eqOne (P : Alg K (constDep 2 (m + 1))) :
    ev K _ (fun k => genPt p (eqOneDef (m + 1)) K (field15 k)) P = ∑ I ∈ (field42 p _ K P).support,
      one11 K m v (ev K _ (sigGenPtConstDep p K m v e) (D p K I P)) * ev K _ (invPow p K m v e) (monomial I 1) := by
  have : (fun k => genPt p (eqOneDef (m + 1)) K (field15 k)) = sigEqGt v e (genPt p (eqOneDef (m + 1)) K) + invPow p K m v e := by
    funext k; simp [invPow]
  rw [this, mul_mul _ _ P subset_rfl]
  simp only [one_sigGen_eq_sigEq]

theorem one_sigGen_mul_invPow {P : Alg K (constDep 2 (m + 1))} {δ : ℝ} (hδ : P ∈ wtLE p _ K 1 δ) (I : Mon (constDep 2 (m + 1))) :
    one11 K m v (ev K _ (sigGenPtConstDep p K m v e) (D p K I P)) * ev K _ (invPow p K m v e) (monomial I 1) ∈
      wtLE p (eqOneDef (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := mem_wtLE_dep_mul2 (eqOne_add_one_le m) (leCoeff_eqOne_add_one_add_one_univ v e) (mem_wtLE_dep_sub I hδ)
  have hI : (monomial I 1 : Alg K (constDep 2 (m + 1))) ∈ wtLE p _ K 1 (wdeg p 1 I) :=
    mem_wtLE_dep_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := mem_wtLE_dep_mul2 (eqOne_add_one_le m) (leCoeff_eqOne_add_one v e) hI
  rw [one_sigGen_eq_sigEq]
  convert mul_mem_wtLE_dep_add h1 h2 using 2
  push_cast; ring

theorem invPow_monomial_one_mem (z : Fin 3 → ℤ) {θ : ℝ} {I : Mon (constDep 2 (m + 1))} (hI : θ < wdeg p 1 I) :
    ev K _ (invPow p K m v e) (monomial I 1) ∈ vanishAt _ K (intPt p K (sig v e z)) (indWt one_one) θ :=
  mem_wtGT_dep (translate_dep_monomial_one (eqOne_add_one_le m) (leCoeff_eqEq_eqOne_add v e z) I) hI

end CoreLib.JetTheory.Jet.NSEq30

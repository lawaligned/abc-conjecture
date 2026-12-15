module
public import Arithmetic.CoreLib.JetTheory.InnerEqZeroOfExistsSet
public import Arithmetic.CoreLib.MetricCone.BigSumUnivEqZero

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W}
namespace ImpImp4
variable (S : ImpImp4 D)

def fn215 (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : OmegaImpZMod W n := fun E =>
  bigSum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : Omega → ZMod (p ^ n)}

theorem zero_eq_zero18 (γ : ℝ → ℝ≥0) (E : Omega → ZMod (p ^ n)) : S.fn215 γ n 0 E = 0 :=
  bigSum_eq_zero2 fun _ _ => MetricCone.zero_ge_zero_smul _

theorem smul_eq_smul25 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : Omega → ZMod (p ^ n)) :
    S.fn215 γ n (t • a) E = t • S.fn215 γ n a E := by
  rw [fn215, fn215, smul_bigSum_eq_bigSum_eq_gt_smul]
  exact bigSum_eq_bigSum4 fun j _ => mul_smul _ _ _

theorem cone_existsLe (hγ : AdmissibleWtAndNot_mem p γ) {j : ℕ} (hj : j ≤ n) (E : Omega → ZMod (p ^ n)) : Cone (S.existsLe n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem smul_add_one (hγ : AdmissibleWtAndNot_mem p γ) (t : ℝ≥0) (j : Fin n) (E : Omega → ZMod (p ^ n)) :
    Cone (S.existsLe n E) (t • S.G γ n (j + 1) E) := .smul t (S.cone_existsLe hγ j.2 E)

theorem aux410 (E : Omega → ZMod (p ^ n)) : Cone (S.existsLe n E) (ofRV W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem cone_existsLe2 (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) (a : Fin n → ℝ≥0) : Cone (S.existsLe n E) (S.fn215 γ n a E) :=
  (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.bigSum_mem fun j _ => S.smul_add_one hγ (a j) j E

theorem add_eq20 (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) (a b : Fin n → ℝ≥0) :
    S.fn215 γ n (a + b) E = S.fn215 γ n a E ⊞₂ S.fn215 γ n b E := by
  rw [fn215, fn215, fn215, ← (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.bigSum_eq_bigSum_eq_gt (fun j _ => S.smul_add_one hγ (a j) j E)
    fun j _ => S.smul_add_one hγ (b j) j E]
  exact bigSum_eq_bigSum4 fun j _ => (smul_eq_add_smul5 _ _ _).symm

theorem eq_smul_add_one (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.fn215 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.bigSum_eq3 (Finset.mem_univ j) (S.smul_add_one hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, MetricCone.zero_ge_zero_smul]

theorem inner__eq_sum_fin2 (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (hE : IsUniform E) (a b : Fin n → ℝ≥0) :
    inner_ (S.fn215 γ n a E) (S.fn215 γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * integralMulRestrictIco p γ γ') * b j' := by
  rw [fn215, fn215, (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.inner__bigSum_eq_sum_mem_sum_mem (fun j _ => S.smul_add_one hγ (a j) j E)
    fun j _ => S.smul_add_one hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_2, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem inner__ofRV_eq_totalOf (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) (a : Fin n → ℝ≥0) :
    inner_ (S.fn215 γ n a E) (ofRV W E) = NSAbsFinEq.totalOf n (integralRestrictIcoDef p γ) a := by
  rw [inner__eq_inner_, fn215, (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.sum_mem_inner__inner__bigSum (S.aux410 E) fun j _ => S.smul_add_one hγ (a j) j E, NSAbsFinEq.totalOf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner__smul_eq_mul_inner_2, S.inner_OfRV hγ j.2 hE]
  push_cast
  ring

theorem eqvIs8 (hγ : AdmissibleWtAndNot_mem p γ) (a : Fin n → ℝ≥0) : EqvIsUniformImp (S.fn215 γ n a) where
  eqv g E hE := by
    rw [fn215, smul_bigSum_eq_bigSum]
    exact bigSum_eq_bigSum4 fun j _ => by rw [smul_comm, (S.eqvIs3 hγ j.2).eqv g E hE]
  inPolar E hE := ((S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).2 _ (S.cone_existsLe2 hγ hE a)).1

theorem eq_gt_mul_eq2 (hγ : AdmissibleWtAndNot_mem p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : IsUniform E) :
    S.fn215 γ n a (fun ω => β * E ω) = S.fn215 γ n a E :=
  bigSum_eq_bigSum4 fun j _ => by rw [S.field121 hγ j.2 β hE]

private theorem eq532 {E E' : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.existsLe n E) x) (hx' : Cone (S.existsLe n E) x') (hy : Cone (S.existsLe n E') y)
    (hy' : Cone (S.existsLe n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 hE
  have sub := (S.inPolar_and_dependsOnRV_of_zeroMem_abs h₁).2
  have sub' := (S.inPolar_and_dependsOnRV_of_zeroMem_abs h₂).2
  exact (dist_pow_eq_dist4 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem add_add (hγ : AdmissibleWtAndNot_mem p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : NSGeneralPosition2.Struct49 χ (S.fn215 γ n a) (S.fn215 γ n b)) (s' : NSGeneralPosition2.Struct49 χ (S.fn215 γ n a') (S.fn215 γ n b')) :
    NSGeneralPosition2.Struct49 χ (S.fn215 γ n (a + a')) (S.fn215 γ n (b + b')) := fun E E' hE => by
  have x2 := NSGeneralPosition2.isUniform_paired_eq_gt_add_mul hE χ
  obtain ⟨h₁, h₂, -⟩ := isUniform_paired_iff_isUniform.1 hE
  have h₃ := (isUniform_paired_iff_isUniform.1 x2).1
  have m := fun {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) => S.cone_existsLe2 hγ hE
  rw [S.add_eq20 hγ h₃, S.add_eq20 hγ h₁, S.add_eq20 hγ h₂, S.eq532 x2 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.eq532 hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem struct26 (hγ : AdmissibleWtAndNot_mem p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, NSAbsFinEq.fn162 a m ≤ NSAbsFinEq.fn162 b m) :
    NSGeneralPosition2.Struct49 χ (S.fn215 γ n a) (S.fn215 γ n b) := by
  have single : ∀ (j : Fin n) t E, IsUniform E →
      S.fn215 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.eq_smul_add_one hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine NSGeneralPosition2.aux89 (ι := Unit) 0
    (P := fun A B => NSGeneralPosition2.Struct49 χ (S.fn215 γ n fun k => A ((), k)) (S.fn215 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.add_add hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.zero_eq_zero18 γ _).trans (S.zero_eq_zero18 γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem eq_gt_lam_mul_sum_smul_ofRV (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.fn215 γ n a) fun E => (lam * ∑ j, a j) • ofRV W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [fn215]
  | succ m =>
    have top : NSGeneralPosition2.Struct49 1 (S.fn215 γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.struct26 hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.eq_smul_add_one hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have eqvIsEqvIsEqvIs := S.eqvIs3 hγ (le_refl (m + 1))
    have mid : EqvIsUniformImp fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, eqvIsEqvIsEqvIs.eqv g E hE], fun E hE => (eqvIsEqvIsEqvIs.inPolar E hE).smul _⟩
    have last := (S.ofRV3 hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (NSGeneralPosition2.struct_one_iff.1 top).trans (S.eqvIs8 hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, eqv_ofRV_omega_imp g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem admissibleWt4 (hγ : AdmissibleWtAndNot_mem p γ) (j i : ℕ) : AdmissibleWt p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, NSGeneralPosition2.admissibleWt_zero]

include S in
private theorem inner__eq2 (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) {j j' : ℕ} (hj : j ≤ n) :
    inner_ (fn244 D n (low γ j) E) (fn244 D n (low γ j') E) = (min j j' : ℕ) * integralMulRestrictIco p γ γ := by
  rw [(add_eq_and_smul (admissibleWt4 hγ j) (admissibleWt4 hγ j') 1 hE).2.2, D.eq_restrictIco (le_trans (by norm_num) S.le20),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => integralMulRestrictIco p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', integralMulRestrictIco]]
  simp

theorem ge_zero_admissibleWt_and (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, AdmissibleWt p (δ i)) ∧ Eq7 (bigSumRangeEq2 W n E) (S.fn215 γ n a E) (fn244 D n δ E) := by
  obtain ⟨E', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  obtain ⟨opposite2, -, -, pred5, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hE hB
  have G : OppositeFlatZeroMem (bigSumRangeEq2 W n E) (bigSumRangeEqGtOfRV W n B E) (NSGeneralPosition2.absExistsAdmissibleWtAndEq D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = fn244 D n (low γ j) E := by
    refine ⟨opposite2, NSGeneralPosition2.zeroMem_absExists2 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact pred5 δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, admissibleWt4 hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.field132 hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.inner__eq2 hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.fn215 γ n a E) _ :=
    Span.bigSum fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = fn244 D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.mem10 span
  exact ⟨δ, hδ, e ▸ G.aux369 span⟩

end ImpImp4
end CoreLib.JetTheory

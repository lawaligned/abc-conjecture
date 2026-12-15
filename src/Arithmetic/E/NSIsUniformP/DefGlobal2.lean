import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.NSAbsFinEq.EqValLtInvFun
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef)

section ZeroLtZero
variable {n : ℕ} {q : ℕ → ℕ}

private theorem coordIdx_ne_coordIdx {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (h6 : q ≠ q') : coordIdx q l ≠ coordIdx q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [coordIdx] at this
  omega

private def eqBoxEq (hq : ∀ i, 2 ≤ q i) (h6 : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) : PosPath n q where
  idx := idx
  box i := Classical.choose (field_eq_field_and (hq i) (hq (i + 1)) (coordIdx_ne_coordIdx (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (h6 i i.2)))
  fn156 i := Classical.choose_spec (field_eq_field_and (hq i) (hq (i + 1)) (coordIdx_ne_coordIdx (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (h6 i i.2)))

private theorem lt_idx_eq_idx (hq : ∀ i, 2 ≤ q i) (h6 : ∀ i < n, q i ≠ q (i + 1)) (c : PosPath n q) (I : Finset CoordIdx) :
    ∃ c' : PosPath n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := coordIdx_not_mem2 (q n) I
  refine ⟨eqBoxEq hq h6 fun i => if i < n then c.idx i else l, fun i hi => by simp [eqBoxEq, hi], ?_⟩
  simpa [PosPath.name, eqBoxEq] using hl

private theorem factorsThru_fin_eq_gt {c : PosPath n q} {I : Finset CoordIdx} (h : ∀ i < n, c.name i ∈ I) :
    FactorsThru (fun ω (i : Fin n) => c.X i ω) (coordsOn I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [PosPath.X, coordOf, PosPath.name] at this ⊢
  rw [this]
end ZeroLtZero

section Sec12
variable [Def2] {A : GlobalSystem} {d : DegreeFn A} {n a : ℕ} {s : Sc} {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} {T : ImpGeLowZero a 𝒮}
  {c c' : PosPath n (size n s)} {I : Finset CoordIdx} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem struct16 (h : Struct43 d T c I u uo R B ς e δ) {R' B' arg33 e' δ' : ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (h8 : ς ≤ arg33) (he : e ≤ e') (hδ : δ ≤ δ') : Struct43 d T c I u uo R' B' arg33 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono h8 fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem struct7 (h : Struct43 d T c I u uo R B ς e δ) (hc : ∀ i < n, c'.idx i = c.idx i) :
    Struct43 d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [PosPath.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + zModDefOmega _ (toInt (c'.X i)) ω) = fun ω i => E ω i + zModDefOmega _ (toInt (c.X i)) ω := by
      funext ω i
      simp only [PosPath.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def ExistsPosPathSize (d : DegreeFn A) (T : ImpGeLowZero a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : PosPath n (size n s)) (I : Finset CoordIdx) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    Struct43 d T c I u uo (s.lam * fn284 s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.lamInvPow 3) (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ nrm u ^ 2 + k * (fn119 n a s ^ 2 / 2) ≤ (s.lam * fn284 s / 10) ^ 2
end Sec12

private theorem mul_le_mul_pow_and_pow_add {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (h9 : ε ≤ 1) (h10 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (h11 : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤ ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have h14 : 0 < t := by linarith
  have h15 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos h14 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have h16 : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have h17 : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := h10.trans hε2
  have h18 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have h19 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have h20 : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos h14 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have h22 : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h24 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos h14 4]
  · rw [le_div_iff₀ h14]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos h14 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos h14 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn h22 (by linarith) h14.le
    have h25 : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h26 : 1 ≤ l := by nlinarith
    have h27 : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem aux70 {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem defGlobal9 (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp) (f3 : FactPrimeNeZero8)
    (d6 : DefGlobalSystemDegreeFn3) : DefGlobalSystemDegreeFn5 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, h10, -, -, -, h15, x2⟩ := d5 hadm
  have hT : (10 : ℝ) ^ 6 ≤ fn284 s := (Arithmetic2.NSDef.le204 le_rfl).trans hadm.ok.1
  have h14 : 0 < fn284 s := by linarith
  have hl : fn284 s ≤ s.lam := by simpa using hadm.ok.pow_le_lam (a := 1) (by have := K.addLe; omega)
  have tendstoAtTop : s.lam ^ 5 ≤ s.J := hadm.ok.lam_pow_le (by have := K.le5; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans tendstoAtTop
  have h16 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < mulAddMul2 n a s := pow_pos (inv_pos.2 h14) _
  have h9 : mulAddMul2 n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 h14.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ fn284 s := (Arithmetic2.NSDef.le247 (n : ℝ)).trans hadm.ok.1
  have hti : s.lamInvPow 3 = s.lam⁻¹ ^ 3 := rfl
  have h17 : fn119 n a s = mulAddMul2 n a s * s.lam / fn284 s := rfl
  have hnum := fun k hk => mul_le_mul_pow_and_pow_add (by linarith) hε0 h9 h10 hn1 hnt (Nat.cast_nonneg k) hk
  have h18 : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.eqEq16 n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := h18 i; omega⟩
  have h19 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.fn65 n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.fn65 n 10 (3 * n + 51 - i)
    rw [e]
    exact h15 _
  have h20 : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := h19 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have h6 : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := h19 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast h18 (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.fn65 n 10) := monotone_nat_of_le_succ fun k => by
      have := h15 k
      have : (s.fn65 n 10 k : ℝ) ≤ s.fn65 n 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.fn65 n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := lt_idx_eq_idx h18 h6 (eqBoxEq h18 h6 fun _ => 0) ∅
  obtain ⟨c₁, hc₁, h22⟩ := lt_idx_eq_idx h18 h6 c₀ (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [PosPath.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have eqGt5 : Loc Z := (NSImpFinSize.loc_coordsOn I₁).aux405 (factorsThru_fin_eq_gt mem₁)
  have hH : H Z ≤ fn284 s ^ 2 / 400 := by
    refine (NSAbsFinEq.NSAux18.le_log_card3 eqGt5).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ fn284 s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, x3⟩ := Arithmetic2.NSDef.abs8 hd 1 (by have := K.le5; omega)
  obtain ⟨w, hw, x4⟩ := Arithmetic2.NSDef.of_abs_iff.1 x3 s hadm.ok Z eqGt5 (by nlinarith)
  set ℓ := toNNRealDefAddMul (invPow s) s.eq24
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ invPow s := by unfold invPow; positivity
    have h24 : ((s.eq24 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (invPow s) s.eq24).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, h24]
    exact max_le (by nlinarith) (by linarith)
  have hF : nrm (ofRV A.toFieldSystem Z) ≤ fn284 s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [nrm_ofRV_pow_eq eqGt5]; nlinarith) (by positivity)).2
  have start : ExistsPosPathSize d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • ofRV (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (dependsOnRV_ofRV eqGt5).mono (factorsThru_fin_eq_gt mem₁) g hg]
    · refine AlmostAll.aux255 (by simp) fun p => ⟨?_, ?_⟩
      · rw [GlobalSystem.pushforwardEq_smul_eq_smul, Struct63.smul_eq_smul43, Struct63.ofRV_eq_ofRV2 _ eqGt5, ← pushforwardEq_ofRV_tow058570_eq p.1 eqGt5, MetricCone.dist_smul_eq_mul_dist]
        have h1 := (pushforwardEq p.1 w _).trans x4
        have h2 : s.lam * s.lamInvPow 1 = 1 := by
          rw [Sc.lamInvPow, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.pushforwardEqRes p.1 w) (y := A.pushforwardEqRes p.1 (ofRV A.toFieldSystem Z))]
      · have := f3 (T.low p) c₁ (d4 hadm p).1 (d4 hadm p).2.1 h20 h18 mem₁
        convert this using 2
        simp
    · exact h22
    · have hw' : nrm w ≤ fn284 s / 20 + s.lamInvPow 1 := by
        have : nrm w ≤ nrm (ofRV A.toFieldSystem Z) + dist w (ofRV A.toFieldSystem Z) :=
          (dist_triangle w (ofRV A.toFieldSystem Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.lamInvPow 1 ≤ fn284 s / 20 := by simpa [Sc.lamInvPow] using hinv
      have h3 : nrm (ℓ • w) ≤ s.lam * fn284 s / 10 := by
        rw [nrm_smul_eq_mul_nrm]
        nlinarith [ℓ.2, zero_le_nrm w]
      have h4 := pow_le_pow_left₀ (zero_le_nrm _) h3 2
      push_cast
      linarith
  have bound : ∀ k, ExistsPosPathSize d T k → 50 * mulAddMul2 n a s ^ 2 * k ≤ fn284 s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (fn119 n a s ^ 2 / 2) * (100 * fn284 s ^ 2) ≤ (s.lam * fn284 s / 10) ^ 2 * (100 * fn284 s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (nrm u)]) (by positivity)
    have h2 : (k : ℝ) * (fn119 n a s ^ 2 / 2) * (100 * fn284 s ^ 2) = 50 * mulAddMul2 n a s ^ 2 * k * s.lam ^ 2 := by
      rw [h17]; field_simp; ring
    have h3 : (s.lam * fn284 s / 10) ^ 2 * (100 * fn284 s ^ 2) = fn284 s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine aux70 ⌊fn284 s ^ 4 / (50 * mulAddMul2 n a s ^ 2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, x5, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, h8, h25, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, x5, hN⟩)
  rw [← h17] at hΨ hτ
  rw [← hti] at h8 h25
  have h11 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h26 : nrm u ≤ 3 / 2 * s.lam * fn284 s := by
    have h2 : nrm u ^ 2 ≤ (s.lam * fn284 s / 10) ^ 2 := by nlinarith [mul_nonneg h11 (sq_nonneg (fn119 n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) h14
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' x6 hst h27 hper using d6 T hd hadm hS (by linarith) (by linarith) h26 x5
  by_cases h28 : ∃ i, fn119 n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := h28
    obtain ⟨c', hc', x7⟩ := lt_idx_eq_idx h18 h6 c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, x6 i,
      struct7 (struct16 (hst i) ?_ ?_ ?_ ?_ ?_) hc', x7, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [h27 i]
  · left
    have h29 : ∀ i, Ψ i ≤ fn119 n a s ^ 2 := fun i => not_lt.1 fun h => h28 ⟨i, h⟩
    have h30 : 0 ≤ fn119 n a s := by linarith
    refine ⟨c, I, u, uo, struct16 hS (by linarith) (by linarith) h25 (by linarith) (by linarith), x5,
      (AlmostAll.almostAll_mul_eq_gt hper).mono h8 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (h29 i)).trans_eq (Real.sqrt_sq h30)
    linarith

end Arithmetic2.E.NSIsUniformP

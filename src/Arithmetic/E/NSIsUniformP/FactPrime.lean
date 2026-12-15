import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.ModP.FactorsThruCoordsOn
import Arithmetic.CoreLib.ModP.PermutePairedEqPaired
import Arithmetic.CoreLib.ModP.IsUniformCoordOf
import Arithmetic.CoreLib.ModP.Indep
import Arithmetic.CoreLib.ModP.IndepPaired

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero13

theorem factorsThru_coordOf_coordsOn {q l : ℕ} {J : Finset CoordIdx} (h : coordIdx q l ∈ J) : FactorsThru (coordOf q l) (coordsOn J) :=
  NSOneAndImp.factorsThru_coordsOn ((dependsOn_coordOf_coordIdx_finset_coordIdx_set q l).mono (by simpa using h))

theorem factorsThru_permute_coordsOn {g : Ren} {J : Finset CoordIdx} (h : Renaming g.1 J) : FactorsThru (permute g (coordsOn J)) (coordsOn J) :=
  fun ω ω' e => by
    have key := (NSOneAndImp.eq_of_renaming_iff.1 h.inv2).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem lt3 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (tendstoAtTop : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (h6 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [h6 (b + 1)] : 0 < q (b + 1))
      have le24 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ tendstoAtTop (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem eq563 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx} {u : W.M.F} {e m J : ℝ} (tendstoAtTop : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (h6 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : Ren, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, permute γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : Omega → Γ) (S : Γ → ℤ) (τ : Ren), Indep T (coordsOn (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → permute τ (coordsOn I) = coordsOn I →
        permute τ (c.X n) = fn210 (c.X n) (S ∘ T) →
        prOf (fun ω => permute τ (permute γ (c.X (n - r))) ω ≠ fn210 (permute γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.one_one _, by simp, fun k _ => rfl, fun T S τ _ _ _ h8 => ?_⟩
    refine (NSLam.prOf_le_prOf fun ω h => ?_).trans (le_of_eq (by simp [prOf]) : prOf (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, NSOneAndImp.permute_one_eq, h8]
    simp [fn210]
  | succ r ih =>
    intro hr
    obtain ⟨γ, x2, x3, h15, h9⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have h16 : k < n := by omega
    have h17 : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, h16⟩
    let B := c.box i
    have field84 : B.field84 = c.idx k := (c.fn156 i).1
    have field67 : B.field67 = c.idx (k + 1) := (c.fn156 i).2
    have permuteCoordOfFieldEqCoordOf : permute (B.g p) (c.X k) = fn210 (c.X k) fun ω => (p : ℤ) * toInt (c.X (k + 1)) ω := by
      have := B.permuteCoordOfFieldEqCoordOf p
      rw [field84, field67] at this
      simpa using this
    have sub : ({coordIdx (q k) B.field84, coordIdx (q (k + 1)) B.field67} : Finset CoordIdx) ⊆ insert (c.name n) I := by
      rw [field84, field67]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k h16)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, x2.mul ((B.eq_gt_eq_gt2 p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [NSOneAndImp.permute_mul_eq_permute]
      have h18 : c.name k' ∉ ({coordIdx (q k) B.field84, coordIdx (q (k + 1)) B.field67} : Finset CoordIdx) := by
        rw [field84, field67]
        have a1 := FactPrimeNeZero13.lt3 tendstoAtTop hq h6 (show k' < k by omega) (by omega)
        have a2 := FactPrimeNeZero13.lt3 tendstoAtTop hq h6 (show k' < k + 1 by omega) (by omega)
        have mulPowLe2 := h6 k
        have mulPow2 := h6 (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [PosPath.name, coordIdx] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [PosPath.name, coordIdx] at this
          omega
      rw [Renaming.permute_eq4 (B.eq_gt_eq_gt2 p) (Finset.disjoint_singleton_right.2 h18) (dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _)]
      exact h15 k' (by omega)
    · intro Γ T S τ hT hS x4 h8
      set Y := permute γ (c.X (k + 1)) with hY
      have h19 : permute γ (c.X k) = c.X k := h15 k (by omega)
      have h20 : permute τ (c.X k) = c.X k := permute_eq3 x4 (FactPrimeNeZero13.factorsThru_coordOf_coordsOn (hI k h16))
      have form : permute (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * toInt Y ω : ℤ) : ZMod (q k)) := by
        rw [NSOneAndImp.permute_mul_eq_permute, permuteCoordOfFieldEqCoordOf]
        funext ω
        have := congrFun h19 ω
        simp only [permute, Function.comp_apply, fn210] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have h22 := h9 T S τ hT hS' x4 h8
      rw [h17] at h22
      have i1 : IsUniform Y := (NSAbsPrOf.isUniform_coordOf3 (h6 (k + 1)) _).permute γ
      have f4 : FactorsThru Y (coordsOn (insert (c.name n) I)) := by
        have h10 : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact NSLam.factorsThru2 (NSPred10.factorsThru_permute (FactPrimeNeZero13.factorsThru_coordOf_coordsOn h10) γ)
          (FactPrimeNeZero13.factorsThru_permute_coordsOn x2)
      have h24 : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm f4 (NSImpFinSize.factorsThru T fun g => (p : ℤ) ^ r * S g)
      have h25 := prOf_eq_gt_ne3 i1 h24 hS'
      have h26 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (FactPrimeNeZero13.lt3 tendstoAtTop hq h6 h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have h27 : (0 : ℝ) < q (k + 1) := by exact_mod_cast (by linarith [h6 (k + 1)] : 0 < q (k + 1))
      have h28 : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ h27, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (NSLam.prOf_le_prOf fun ω h => ?_).trans ((NSLam.prOf_eq_gt_or h22 (h25.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : permute τ (fun ω => c.X k ω + (((p : ℤ) * toInt Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * toInt (permute τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun h20 ω
        simp only [permute, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have h11 : toInt (permute τ Y) ω = toInt Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [toInt]
        rw [show permute τ Y ω = fn210 Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [fn210, h11]
      push_cast
      ring

theorem pred_smul_mul {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx} {u : W.M.F} {e m J : ℝ} (tendstoAtTop : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (h6 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : DependsOnRV (coordsOn I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (h14 : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordsOn (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    Pred38 (coordsOn (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := coordsOn (insert (c.name n) I) with eqGt5
  have h10 : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, x2, x3, -, h9⟩ := eq563 c tendstoAtTop hq h6 hI he hm (n - i) (by omega)
  rw [h10] at h9
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have h15 : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have i1 : IsUniform Z := isUniform_coordsOn _
  have i2 : Indep (permute γ Z) T := Indep.mono hT.symm (factorsThru_permute_coordsOn x2) (NSImpFinSize.factorsThru3 T)
  obtain ⟨γ₁, h16, h17⟩ := NSImpFinSize.permute_eq_and_permute_eq (i1.1.paired hT.1) ((i1.permute γ).1.paired hT.1)
    (NSImpFinSize.eqGt_paired hT.symm i2 (NSImpFinSize.eqGt32 i1 (i1.permute γ)) fun _ => rfl)
  have i3 : Indep (c.X n) (coordsOn I) :=
    indep11 (dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _) (NSImpFinSize.dependsOn_coordsOn_set_coordIdx I) (Finset.disjoint_singleton_left.2 hnI)
  have i4 : Indep (paired (c.X n) (coordsOn I)) T :=
    Indep.mono hT.symm (NSLam.factorsThru_paired4 (factorsThru_coordOf_coordsOn (Finset.mem_insert_self _ _))
      (NSCondProjCoords.factorsThru_coordsOn (Finset.subset_insert _ _))) (NSImpFinSize.factorsThru3 T)
  have i5 : Indep (c.X n) (paired T (coordsOn I)) :=
    Indep.mono (indep6 i3 i4) (NSImpFinSize.factorsThru3 _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h8, x5⟩ := permute_eq_gt_add (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (NSAbsPrOf.isUniform_coordOf3 (h6 n) _) i5
    (NSLam.factorsThru2 (NSImpFinSize.factorsThru T fun g => ((S' g : ℤ) : ZMod (q n)))
      (NSImpFinSize.factorsThru_paired3 T (coordsOn I)))
  have h18 : permute τ T = T := funext fun ω => congrArg Prod.fst (congrFun x5 ω)
  have x4 : permute τ (coordsOn I) = coordsOn I := funext fun ω => congrArg Prod.snd (congrFun x5 ω)
  have h19 : permute γ₁⁻¹ T = T := by
    calc permute γ₁⁻¹ T = permute γ₁⁻¹ (permute γ₁ T) := by rw [h17]
      _ = T := permute_inv_permute_eq2 γ₁ T
  have h1 : permute γ₁ (c.X i) = permute γ (c.X i) := by
    rw [← hx]
    show x ∘ permute γ₁ Z = x ∘ permute γ Z
    rw [h16]
  have i6 : IsUniform (c.X i) := NSAbsPrOf.isUniform_coordOf3 (h6 i) _
  have h20 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [NSOneAndImp.permute_mul_eq_permute, NSOneAndImp.permute_mul_eq_permute, h17, h18, h19]
  · have h22 : fn210 (c.X i) (S ∘ T) = permute γ₁⁻¹ (fn210 (permute γ₁ (c.X i)) (S ∘ T)) := by
      calc fn210 (c.X i) (S ∘ T) = fn210 (permute γ₁⁻¹ (permute γ₁ (c.X i))) (S ∘ permute γ₁⁻¹ T) := by rw [permute_inv_permute_eq2, h19]
        _ = permute γ₁⁻¹ (fn210 (permute γ₁ (c.X i)) (S ∘ T)) := rfl
    have h24 : Loc fun ω => permute τ (permute γ₁ (c.X i)) ω ≠ fn210 (permute γ₁ (c.X i)) (S ∘ T) ω :=
      NSAbsPrOf.loc_eq_gt2 ((i6.permute γ₁).permute τ).1 ((i6.permute γ₁).1.paired hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, NSOneAndImp.permute_mul_eq_permute, NSOneAndImp.permute_mul_eq_permute, h22]
    rw [show (fun ω => permute γ₁⁻¹ (permute τ (permute γ₁ (c.X i))) ω ≠ permute γ₁⁻¹ (fn210 (permute γ₁ (c.X i)) (S ∘ T)) ω) =
      permute γ₁⁻¹ (fun ω => permute τ (permute γ₁ (c.X i)) ω ≠ fn210 (permute γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      prOf_permute_eq_prOf γ₁⁻¹ h24, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [h15]; exact (hS ω).1
    have key := h9 T S' τ hT hS' x4 h8
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext h15] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans h14
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ tendstoAtTop.le) (by norm_num)
  · have d4 : DependsOnRV Z u := hu.mono (NSCondProjCoords.factorsThru_coordsOn (Finset.subset_insert _ _))
    have h25 : γ₁ • u = γ • u := by
      have := d4 (γ⁻¹ * γ₁) (by rw [NSOneAndImp.permute_mul_eq_permute, h16, permute_inv_permute_eq2])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h26 : τ • u = u := hu τ x4
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, h25]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, h26, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, MetricCone.dist_smul_eq_mul_dist]
    have a0 : (0 : ℝ) ≤ a := a.2
    have h27 : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem zero_lt_toNN_and {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : ModP.Struct39 p η l) :
    0 < toNNRealDefAddMul η l ∧ ((l / toNNRealDefAddMul η l : ℝ≥0) : ℝ) ≤ 2 := by
  have field51 : (2 : ℝ) ≤ l := h.field51
  have divLe : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.ltOneDiv, h.zeroLt6]
  have zero_lt12 : 0 < lo η l := by linarith
  have coe : ((toNNRealDefAddMul η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ zero_lt12.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact zero_lt12, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ zero_lt12]
  linarith

theorem aux469 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : ImpGeZeroImpOmega W} (L : Zero4 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : PosPath n q) {I : Finset CoordIdx}
    {u : W.M.F} (elimEqGtInlInr : ModP.Struct39 p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : DependsOnRV (coordsOn I) u)
    (hA : Pred43 L c I δ u) (f3 : FactPrimeNeZero15) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ coordsOn (insert (c.name n) I) = c.X i) :
    Pred53 (coordsOn (insert (c.name n) I)) x ((l / toNNRealDefAddMul η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := coordsOn (insert (c.name n) I) with eqGt5
  have d4 : DependsOnRV Z u := hu.mono (NSCondProjCoords.factorsThru_coordsOn (Finset.subset_insert _ _))
  obtain ⟨E', h15, x5⟩ := isUniform_and_indep_of_exists_omega (Fin n → ZMod (p ^ n)) (isUniform_coordsOn (insert (c.name n) I)).1
  let xs : (Omega → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => toNNRealDefAddMul η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : Omega → Fin n → ZMod (p ^ n)}, IsUniform E → ∀ k, IsUniform fun ω => E ω k :=
    fun {E} hE k => ((isUniform_eq_gt_iff (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : Omega → Fin n → ZMod (p ^ n)}, IsUniform E → ∀ k, InPolar (xs E k) ∧ DependsOnRV (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).eqvIsEqvIsEqvIs.inPolar _ (NSAux15.isUniform_truncMod_comp (Nat.sub_le _ _) (comp hE k))).smul _,
      dependsOnRV_smul2 (((L.good (n - k)).eqvIsEqvIsEqvIs.eqv.dependsOnRV (NSAux15.isUniform_truncMod_comp (Nat.sub_le _ _) (comp hE k))).mono
        (NSImpFinSize.factorsThru (fun ω => E ω k) (truncMod p (n - k)))) _⟩
  have h16 : condProj Z u = u := Convexity.proj_eq3 ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2) d4
  have proj : ∀ {E : Omega → Fin n → ZMod (p ^ n)}, IsUniform E → Indep E Z →
      condProj (paired (fun ω => E ω i) Z) (eqGt11 L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE x6
    have lamGeZeroSmulIndic := ((isUniform_eq_gt_iff (E := fun k ω => E ω k)).1 hE).2
    have peel : eqGt11 L n E = xs E i ⊞₂ bigSum (Finset.univ.erase i) (xs E) :=
      f3 lamGeZeroSmulIndic (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, x7, hmem, hN⟩ := zeroMem_and_mem_and_mem_inPolar lamGeZeroSmulIndic (hxs hE)
    have inPolar : InPolar (bigSum (Finset.univ.erase i) (xs E)) :=
      hN _ (ZeroZero.bigSum ⟨x7.zero, x7.smul, x7.box⟩ fun k _ => hmem k)
    have h17 : DependsOnRV (fun ω (β : {β // β ≠ i}) => E ω β) (bigSum (Finset.univ.erase i) (xs E)) :=
      ZeroZero.bigSum (zeroZero_abs_dependsOnRV_and _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h18 := NSFintypeDecidableEq.indep6 (E := fun k ω => E ω k) hE i
    have h19 : Indep (paired (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono x6 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (NSImpFinSize.factorsThru3 Z)
    rw [peel, condProj_paired_eq_condProj3 h18 h19 (NSImpFinSize.factorsThru3 Z) (hxs hE i).1 (hxs hE i).2 inPolar h17 d4,
      h16]
  have h20 : FactorsThru (fun ω (k : Fin n) => zModDefOmega (p ^ n) (toInt (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := factorsThru_coordOf_coordsOn (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [zModDefOmega, toInt]
    rw [hk]
  obtain ⟨hF₀, x8⟩ := NSLam.shift h15 x5 h20
  have hF : IsUniform fun ω (k : Fin n) => E' ω k + zModDefOmega (p ^ n) (toInt (c.X k)) ω := hF₀
  have h22 : Indep (fun ω (k : Fin n) => E' ω k + zModDefOmega (p ^ n) (toInt (c.X k)) ω) Z := x8
  have h24 : FactorsThru (fun ω => zModDefOmega (p ^ n) (toInt (c.X i)) ω) Z := fun ω ω' e => congrFun (h20 ω ω' e) i
  have congr : ∀ w : W.M.F, condProj (paired (fun ω => E' ω i + zModDefOmega (p ^ n) (toInt (c.X i)) ω) Z) w =
      condProj (paired (fun ω => E' ω i) Z) w := fun w => condProj_eq_condProj
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have h11 := h24 ω ω' e2
      simp only at h11
      exact Prod.ext (show E' ω i + zModDefOmega (p ^ n) (toInt (c.X i)) ω = E' ω' i + zModDefOmega (p ^ n) (toInt (c.X i)) ω' by
        rw [e1, h11]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have h11 := h24 ω ω' e2
      simp only at h11
      rw [h11] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' h15 (Indep.mono x5 (NSImpFinSize.factorsThru3 _) (NSCondProjCoords.factorsThru_coordsOn (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + zModDefOmega (p ^ n) (toInt (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h22, ← proj h15 x5, congr]
    exact (dist_condProj_le_dist _ _ _).trans above
  set E₀ : Omega → ZMod (p ^ (n - i)) := truncMod p (n - i) ∘ fun ω => E' ω i with h25
  have h26 : (truncMod p (n - i) ∘ fun ω => E' ω i + zModDefOmega (p ^ n) (toInt (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h27 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h25, h27, zModDefOmega, toInt, Int.cast_natCast]
    rw [truncMod_add_eq_truncMod (Nat.sub_le _ _), NSAux15.truncMod_zMod_pow_eq (Nat.sub_le _ _)]
  obtain ⟨h28, x9⟩ := zero_lt_toNN_and elimEqGtInlInr
  have i1 : IsUniform E₀ := NSAux15.isUniform_truncMod_comp (Nat.sub_le _ _) (comp h15 i)
  have i2 : Indep E₀ Z :=
    Indep.mono x5 (fun ω ω' e => by simp only [h25, Function.comp_apply, e]) (NSImpFinSize.factorsThru3 Z)
  refine isUniform10 (eqv_smul (L.good _).eqvIsEqvIsEqvIs.eqv l) (dependsOnRV_smul2 d4 _) i1 i2 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / toNNRealDefAddMul η l) • u = (l / toNNRealDefAddMul η l) • (toNNRealDefAddMul η l • y ⊞₂ u) := fun y => by
    rw [smul_eq_smul, smul_smul, div_mul_cancel₀ _ h28.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, MetricCone.dist_smul_eq_mul_dist]
  have h29 : dist (toNNRealDefAddMul η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (toNNRealDefAddMul η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← h26]
    exact key
  calc ((l / toNNRealDefAddMul η l : ℝ≥0) : ℝ) * _ ≤ ((l / toNNRealDefAddMul η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left h29 (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right x9 d0

end FactPrimeNeZero13

theorem factPrime93 (f3 : FactPrimeNeZero15) : FactPrimeNeZero13 := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum elimEqGtInlInr hq h6 hI hnI hu hA he hm h14 i x hx
  have tendstoAtTop : 1 < J := by nlinarith [hnum.entropy.2.1, hnum.entropy.2.2]
  exact ⟨FactPrimeNeZero13.pred_smul_mul c tendstoAtTop hq h6 hI hnI hu he hm h14 i x hx (FactPrimeNeZero13.zero_lt_toNN_and elimEqGtInlInr).2,
    FactPrimeNeZero13.aux469 L c elimEqGtInlInr hI hu hA f3 i x hx⟩

end Arithmetic2.E.NSIsUniformP

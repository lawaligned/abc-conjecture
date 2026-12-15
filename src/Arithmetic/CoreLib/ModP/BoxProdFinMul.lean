module

public import Arithmetic.CoreLib.ModP.SumMemTheorem

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {I : Type} [Fintype I]

theorem mem_boxProd_one_iff {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (boxProd A).1 ↔ ∀ j, s j ∈ oneComapEqGt (A j) := mem_boxProd_one_iff_eq_gt_mem A s
theorem mem_oneComap_map_coordOf {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ oneComapEqGt (S.map (coordOf K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, actOn M.W (coordOf K n j) s = fun _ => s j := fun s =>
    CoreLib.actOn_eq_gt (fun _ => j) (coordOf K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [mem_oneComap_iff_eq_gt_mem, LatticeSystem.Sub.mem_map_one_iff_exists_mem_one, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem pred_one5 (X : SatIsSaturatedNamespace M) {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hu : u * u = u) (hX : ∀ e, (X.b e).Pred u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.fn125 γ q).Pred u.1 := by
  refine (LatticeSystem.Sub.eq_mapEnd_top_mapEnd hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).pullback (linFactorZeroPow γ e)).map (trunc K q e)).Pred u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.2 (LatticeSystem.actOn_eq_gt_eq u.1 _ s ▸ hX e _ hs), LatticeSystem.actOn_eq_gt_eq u.1 _ s⟩
  have le : ((X.b e).pullback (linFactorZeroPow γ e)).map (trunc K q e) ≤ X.fn125 γ q :=
    le_iSup (fun e => ((X.b e).pullback (linFactorZeroPow γ e)).map (trunc K q e)) e
  exact ((LatticeSystem.Sub.eq_mapEnd_top_mapEnd hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem eq_gt_field_mem (X : SatIsSaturatedNamespace M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (fn2.pull r (X.fn125 γ) n).1) (field14 : Fin m → Fin n)
    (hix : ∀ b, (field14 b : ℕ) = r * b + ρ) : (fun b => s (field14 b)) ∈ (X.fn125 γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.1 ((iInf_le (fun ρ : Fin r => (X.fn125 γ _).pullback (zero4 K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [CoreLib.actOn_eq_gt (fun b => (⟨_, lt b⟩ : Fin n)) (zero4 K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.map_trunc_eq hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [CoreLib.actOn_eq_gt (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem mul_add_le_mul {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace ImpIdemMul
variable {F : ImpIdemMul M I} {x : I → ℤ}
theorem Struct41.mem_oneComap_iff_exists_mem {c : ProjLine.OppositePair M} {f : I → ℤ} (hc : F.Struct41 c f) (X : SatIsSaturatedNamespace M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ oneComapEqGt (X.fn237 γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.fn125 γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ oneComapEqGt (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.aux29]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.aux29]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.step_sub_eq_abs]; simp
  simp only [SatIsSaturatedNamespace.fn237, e₁, e₂, e₃, mem_oneComap_iff_mem_oneComap_and_mem, mem_oneComap_iff_exists_mem_oneComap_exists, mem_oneComap_map_coordOf]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, fn94, e⟩, hy⟩
    have hj := mem_boxProd_one_iff.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, mem_boxProd_one_iff.1 hs', ?_⟩
    rw [← F.mem_iff_eq_mem.1 hy, ← e, map_add, eq_zero43 fn94 (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact eq330 hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, mem_boxProd_one_iff.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (mem_oneComap2 hj (by tiles)), ?_⟩, mem_oneComap2 hj (by tiles)⟩
    have := F.inter_add_inter_eq2 Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, univ_eq] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def boxProdFinMul (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ boxProd fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    boxProd fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    boxProd fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem mem_oneComap_boxProd_iff {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ oneComapEqGt (F.boxProdFinMul x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ oneComapEqGt (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, fn94, rfl⟩ := LatticeSystem.Sub.mem_one_iff_exists_mem_one_exists.1 ht
    refine ⟨s, hs, mem_boxProd_one_iff.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.mem_iff_eq_mem.1 (mem_boxProd_one_iff.1 ht' i), Pi.add_apply, map_add,
      eq_zero43 (mem_boxProd_one_iff.1 fn94 i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact eq330 (mem_boxProd_one_iff.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨LatticeSystem.Sub.mem_one_iff_exists_mem_one_exists.2 ⟨s, ⟨hs, mem_boxProd_one_iff.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), mem_boxProd_one_iff.2 fun i =>
        Submodule.neg_mem _ (mem_oneComap2 (hs' i) (by tiles)), funext fun i => ?_⟩,
      mem_boxProd_one_iff.2 fun i => mem_oneComap2 (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (actOn_eq_sum_smul _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.inter_add_inter_eq2 Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, univ_eq] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem pred_boxProd {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (tendstoAtTop : ∀ m, J.Pred (F.p {k | h k = m})) :
    F.Pred51 h (F.boxProdFinMul x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := mem_oneComap_boxProd_iff.1 hw
  refine mem_oneComap_boxProd_iff.2 ⟨_, tendstoAtTop m s hs, fun i => mem_oneComap2 (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, eq_inter, Set.inter_comm]

theorem boxProd_le {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SatIsSaturatedNamespace M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.boxProdFinMul x R (X.fn125 γ _)) ≤ X.fn262 := by
  obtain ⟨c, rfl, hc⟩ := F.eq103 hx
  rw [← SatIsSaturatedNamespace.dimOf_eq4 hγ X c, ← F.eq507 (-x)]
  refine ModularVal.le79 (le218 fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := mem_oneComap_boxProd_iff.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => eq_zero43 (F.mem35 _ _) ?_) (by simp), eq_inter, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine oneComap_le_oneComap (le_iSup _ j) ((hc.mem_oneComap_iff_exists_mem X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact mem_oneComap (hs' i) ((comp i).symm.trans (eq_zero43 hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (eq330 hz' (by tiles))
  · rw [eq_zero43 hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem pull_ptMatrix_eq_ptMatrix_one {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SatIsSaturatedNamespace M) (Λ : Struct34 K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : ProjLine.OppositePair M} (hc : F.Struct41 c fun k => Λ.q * x k + w k) :
    (X.pull Λ).fn275 (ptMatrix s₀) c = F.eq53 (-x) (F.eq53 w (F.boxProdFinMul x R (X.fn125 (ptMatrix (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (ptMatrix s).det ≠ 0 := fun s => by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.eq103 (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [SatIsSaturatedNamespace.eq542 (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine ModularVal.eq179 (iSup_le fun j => le229 fun y hy => ?_) ?_
  swap
  · rw [eq507, eq507, FinSystem.eq_dimOf ((X.pull Λ).fn275 _ _), SatIsSaturatedNamespace.dimOf_eq4 (det s₀), (X.pull_eq3 Λ).1]
    exact boxProd_le hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.mem_oneComap_iff_exists_mem _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have fn162 : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => mul_add_le_mul (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, fn162]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [eq_zero43 (F.mem_iff_eq_mem.2 (F.univ_eq _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let field14 : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (field14 b) ∈ oneComapEqGt (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine oneComap_le_oneComap (le227 fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (field14 b))
    have e : (field14 b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, field14, fn162, add_assoc] using hk
  rw [SatIsSaturatedNamespace.pull_eq_pull2] at hs
  have tendstoAtTop := eq_gt_field_mem X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs field14 fun _ => rfl
  have h₁ := mem_eq_mem (f := w) (n := u)
    ((mem_oneComap_boxProd_iff (x := x)).2 ⟨_, tendstoAtTop, fun b => oneComap_le_oneComap (le227 (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => mem_oneComap2 (hf b) (by split_ifs <;> tiles))
  have h₂ := mem_eq_mem (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [eq_inter]; exact mem_oneComap2 (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), eq_inter, eq_inter] at h₂
  · rw [show j = field14 ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [eq330 (F.mem_iff_eq_mem.2 (F.univ_eq _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [eq_inter, eq_inter]
    exact eq_zero43 (hf b) (by tiles)
end ImpIdemMul
end CoreLib.ModP.NSImpIdemMul

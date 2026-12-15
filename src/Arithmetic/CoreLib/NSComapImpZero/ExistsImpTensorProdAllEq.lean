module

public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
import Support.NSAux.MulFinEqGtIndic

@[expose] public section

open Finset Filter Topology

namespace CoreLib.NSComapImpZero

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def ExistsImpTensorProdAllEq (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ExistsImpEq S (tensorProd (allEq (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem existsImp_allEq_eq_univ_finset_allEq_eq {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    ExistsImpEq (allEq (A := A) (univ : Finset V)) (allEq (A := Fin J) univ) :=
  ExistsImpEq.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [allEq]

theorem ExistsImpTensorProdAllEq.existsImp17 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpEq S (tensorProd (allEq (A := A) univ) T)) : ExistsImpTensorProdAllEq J S T :=
  h.trans ((existsImp_allEq_eq_univ_finset_allEq_eq hA).tensorProd (ExistsImpEq.aux37 T))

theorem ExistsImpTensorProdAllEq.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : ExistsImpEq S' S)
    (h : ExistsImpTensorProdAllEq J S T) : ExistsImpTensorProdAllEq J S' T := h'.trans h

theorem ExistsImpTensorProdAllEq.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ExistsImpTensorProdAllEq J S T)
    (h' : ExistsImpEq T T') : ExistsImpTensorProdAllEq J S T' := h.trans ((ExistsImpEq.aux37 _).tensorProd h')

protected theorem ExistsImpTensorProdAllEq.tensorProd {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : ExistsImpTensorProdAllEq J S T) (h' : ExistsImpTensorProdAllEq J' S' T') : ExistsImpTensorProdAllEq (J * J') (tensorProd S S') (tensorProd T T') := by
  refine ExistsImpTensorProdAllEq.existsImp17 (A := Fin J × Fin J') (by simp) ((ExistsImpEq.tensorProd h h').trans ?_)
  refine ExistsImpEq.trans (T := tensorProd (tensorProd (allEq (A := Fin J) univ) (allEq (A := Fin J') univ)) (tensorProd T T')) ?_
    ((existsImp_tensorProd_allEq_eq univ).1.eq52.tensorProd (ExistsImpEq.aux37 _))
  exact ExistsImpEq.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [tensorProd]; ring

protected theorem ExistsImpTensorProdAllEq.powerOf {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ExistsImpTensorProdAllEq J S T) (n : ℕ) :
    ExistsImpTensorProdAllEq (J ^ n) (powerOf n S) (powerOf n T) :=
  ExistsImpTensorProdAllEq.existsImp17 (A := Fin n → Fin J) (by simp) <| (ExistsImpEq.powerOf h n).trans <| (powerOf_tensorProd_powerOf _ _ n).1.eq52.trans <|
    (existsImp_powerOf_allEq_eq univ n).1.eq52.tensorProd (ExistsImpEq.aux37 _)

theorem ExistsImpTensorProdAllEq.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    ExistsImpTensorProdAllEq (Fintype.card (∀ v, X v)) S T := by
  classical
  refine ExistsImpTensorProdAllEq.existsImp17 (A := ∀ v, X v) rfl ((ExistsImpEq.twistBy S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : ExistsImpEq (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := ExistsImpEq.existsImp_eq_gt_prod (fun _ _ => 1) hT
  refine ExistsImpEq.trans (T := tensorProd (allEq (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((ExistsImpEq.aux37 _).tensorProd one)
  exact ExistsImpEq.sub' (fun _ a => (a, ())) fun x => by simp [tensorProd]

theorem existsImp_push (S : (∀ v, X v) → ℚ) : ExistsImpEq S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact ExistsImpEq.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem existsImp_push2 (S : (∀ v, X v) → ℚ) : ExistsImpEq (push id S) S := ExistsImpEq.sub' (fun v z => z v) fun _ => rfl

theorem mulFin_push_le_mulFin [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : ImpZeroImp V, F.val (defSumLogStruct S id) ≤ F.val (defSumLogStruct T id)) {φ : NSAux31.FinFintypeImpAttributeFin ℚ V → ℝ} (hφ : NSAux31.Struct14 φ) :
    φ (NSAux31.mulFinFintypeEq (push id S)) ≤ φ (NSAux31.mulFinFintypeEq (push id T)) := by
  obtain ⟨F, hF⟩ := ImpZeroImp.eq_log_mulFin_push hφ
  have h6 := h F
  rw [hF, hF] at h6
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 (id : V → V))
  have hT := hφ.one_le15 _ t ht
  rcases (hφ.zero_le29 (NSAux31.mulFinFintypeEq (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 h6

theorem and_le_and2 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : ImpZeroImp V, F.val (defSumLogStruct S id) ≤ F.val (defSumLogStruct T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ ExistsImpTensorProdAllEq J (powerOf (m * k) S) (powerOf (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (powerOf_ne_zero (push_ne_zero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, tendstoAtTop, R, hR, hsum⟩ := NSAux31.aux44 (NSAux31.powerOf k (push id S)) (NSAux31.powerOf k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.zero_le29 _) (mulFin_push_le_mulFin h0 h hφ) k
  refine ⟨m, J, hm, tendstoAtTop, ?_⟩
  have moveOneOffPart : ExistsImpTensorProdAllEq J (powerOf m (powerOf k (push id S))) (powerOf m (powerOf k (push id T))) := by
    have := ExistsImpEq.aux16 (S := R) (T := powerOf m (powerOf k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (moveOneOffPart.left ((existsImp_powerOf_mul_powerOf S m k).1.eq52.trans (((existsImp_push S).powerOf k).powerOf m))).right
    ((((existsImp_push2 T).powerOf k).powerOf m).trans (existsImp_powerOf_mul_powerOf T m k).2.eq52)

theorem ExistsImpTensorProdAllEq.fn211 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : ExistsImpTensorProdAllEq J (powerOf N S) (powerOf N T)) (l r : ℕ) :
    ExistsImpTensorProdAllEq (J ^ l * Fintype.card (∀ v, X v) ^ r) (powerOf (l * N + r) S) (powerOf (l * N + r) T) :=
  ((((h.powerOf l).left (existsImp_powerOf_mul_powerOf S l N).1.eq52).right (existsImp_powerOf_mul_powerOf T l N).2.eq52).tensorProd ((ExistsImpTensorProdAllEq.card S h0).powerOf r)).left
    (powerOf_add_powerOf S _ r).1.eq52 |>.right (powerOf_add_powerOf T _ r).2.eq52

theorem pow_le_exp_mul {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (tendstoAtTop : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left tendstoAtTop l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem le_exp_mul_and_existsImp_powerOf [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : ImpZeroImp V, F.val (defSumLogStruct S id) ≤ F.val (defSumLogStruct T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ ExistsImpTensorProdAllEq J (powerOf n S) (powerOf n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have h6 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, tendstoAtTop, hcov⟩ := and_le_and2 h0 h k
  set c := Fintype.card (∀ v, X v)
  have h8 : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [h8] with n hn
  have h9 : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, h9 ▸ hcov.fn211 h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := pow_le_exp_mul (l := n / (m * k)) hk tendstoAtTop (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 h6)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end CoreLib.NSComapImpZero

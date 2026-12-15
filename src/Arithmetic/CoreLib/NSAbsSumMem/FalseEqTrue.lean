module

public import Arithmetic.CoreLib.Counting.ZModDefExistsFin
public import Arithmetic.CoreLib.ExistsImpAndExistsImpTheoremImp

@[expose] public section

open Finset

namespace CoreLib.NSAbsSumMem.NSDef4

open Counting

variable {V P Y Y' : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [Fintype Y']
  {NS3 : V → Type} {en : P → Bool → V}

def ExistsImpSignType (en : P → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, NS3 v) → ℤ) : Prop :=
  ∃ A : ∀ v, NS3 v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : P → Y, ∏ v, (A v (x v) y : ℤ)

omit [DecidableEq V] in
theorem ExistsImpSignType.existsImp2 {t : (∀ v, NS3 v) → ℤ} (h : ExistsImpSignType en Y t) (hY : Fintype.card Y' = Fintype.card Y) :
    ExistsImpSignType en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp => congrArg e (hy p hp), fun x => ?_⟩
  rw [ht]
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl P) e) _ _ fun y => rfl).symm

theorem existsImp_eq_gt_iff {l : ℕ} {t : (∀ v, NS3 v) → ℤ} : ExistsImpFin en (fun _ => l) t ↔ ExistsImpSignType en (Fin (2 ^ l)) t :=
  Iff.rfl

omit [DecidableEq V] in
theorem existsImp_eq_zero [Nonempty V] : ExistsImpSignType (NS3 := NS3) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩

omit [DecidableEq V] in
theorem ExistsImpSignType.aux69 {t : (∀ v, NS3 v) → ℤ} (h : ExistsImpSignType en Y t) (x : ∀ v, NS3 v) :
    |t x| ≤ Fintype.card Y ^ Fintype.card P := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans_eq (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp

omit [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] in
private theorem eq106 [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (v : V) :
    ∃ p b, en p b = v :=
  hc (fun v => ∃ p b, en p b = v) (fun p => iff_of_true ⟨p, false, rfl⟩ ⟨p, true, rfl⟩)
    (en (Classical.arbitrary P) false) v ⟨_, _, rfl⟩

omit [DecidableEq V] in
theorem existsImp_sum {N : Type} [Fintype N] [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, NS3 v) → ℤ} (ht : ∀ c, ExistsImpSignType en Y (t c)) : ExistsImpSignType en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  choose edge x2 using eq106 hc
  let B : ∀ v, NS3 v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (edge v)).2 then A (y (edge v)).2 v x fun p => (y p).1 else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · have he := hy _ (x2 v)
    refine if_congr (forall₂_congr fun p hp => by rw [hy p hp, he]) ?_ rfl
    rw [he]
    exact hA _ v x _ _ fun p hp => by rw [hy p hp]
  simp only [Finset.sum_apply, ht]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun (q : N × (P → Y)) p => (q.2 p, q.1)) ?_ _ _ (fun y hy => ?_) fun q => ?_
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    exact Prod.ext (congrArg (fun z => (z (Classical.arbitrary P)).2) h)
      (funext fun p => congrArg (fun z => (z p).1) h)
  ·
    by_contra h0
    have hloc : ∀ p b, (y p).2 = (y (edge (en p b))).2 := fun p b => by
      by_contra h6
      refine h0 (prod_eq_zero (mem_univ (en p b)) ?_)
      simp only [B]
      rw [ite_eq_right fun h => h6 (h p ⟨b, rfl⟩), SignType.coe_zero]
    let p₀ := Classical.arbitrary P
    have h8 : ∀ v, (y (edge v)).2 = (y p₀).2 := fun v =>
      hc (fun v => (y (edge v)).2 = (y p₀).2) (fun p => by rw [← hloc, ← hloc]) _ v (hloc p₀ false).symm
    exact hy ⟨((y p₀).2, fun p => (y p).1), funext fun p => Prod.ext rfl ((hloc p false).trans (h8 _)).symm⟩
  · simp [B]

theorem existsImp_eq_gt_add_sum_mem [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (tendstoAtTop : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, NS3 v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, ExistsImpFin en (fun _ => l) (t j)) :
    ExistsImpFin en (fun _ => l + w) (∑ j ∈ s, t j) := by
  classical
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let t' : Fin (2 ^ w) → (∀ v, NS3 v) → ℤ := Function.extend (Fin.castLE tendstoAtTop) (fun j => if j ∈ s then t j else 0) 0
  have hinj := Fin.castLE_injective tendstoAtTop
  have hsum : ∑ j ∈ s, t j = ∑ c, t' c := by
    rw [← Fintype.sum_ite_mem]
    exact Fintype.sum_of_injective _ hinj _ _ (fun c hc => Function.extend_apply' _ _ _ hc)
      fun j => by simp only [t', hinj.extend_apply]
  have ht' : ∀ c, ExistsImpSignType en (Fin (2 ^ l)) (t' c) := fun c => by
    by_cases hc : ∃ j, Fin.castLE tendstoAtTop j = c
    · obtain ⟨j, rfl⟩ := hc
      simp only [t', hinj.extend_apply]
      split_ifs
      exacts [ht j, existsImp_eq_zero]
    · simp only [t', Function.extend_apply' _ _ _ hc]
      exact existsImp_eq_zero
  rw [hsum, existsImp_eq_gt_iff]
  exact (existsImp_sum hc ht').existsImp2 (by simp [pow_add])

abbrev Def5 (en : P → Bool → V) (v : V) : Type := {q : P × Bool // en q.1 q.2 = v}

def falseEqTrue (en : P → Bool → V) (Y : Type) [DecidableEq Y] (z : ∀ v, Def5 en v → Y) : ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0

variable [DecidableEq Y]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem integral_falseEq : Integral (falseEqTrue en Y) := fun z => by
  unfold falseEqTrue
  split_ifs
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem falseEq_ne_zero [Nonempty Y] : falseEqTrue en Y ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ _ => Classical.arbitrary Y, by simp [falseEqTrue]⟩

theorem existsImp_falseEq_eq_gt_falseEq : ExistsImpEqGtDef (falseEqTrue2 en fun _ => Y) (falseEqTrue en Y) :=
  ExistsImpEqGtDef.sub' (fun _ z q => z q.1.1) fun _ => rfl

theorem existsImp_fin_imp_and {X : V → Type} {n : ℕ} (A : ∀ v, X v → (Fin n → Def5 en v → Y) → SignType)
    (r : ∀ v, NS3 v → X v) : ∃ t : (∀ v, NS3 v) → ℤ, ExistsImpSignType en (Fin n → Y) t ∧
      ∀ x, aux7 A (powerOf n (falseEqTrue en Y)) (fun v => r v (x v)) = t x := by
  refine ⟨_, ⟨fun v x y => A v (r v x) fun i (q : Def5 en v) => y q.1.1 i, fun v x y y' hy => ?_, fun _ => rfl⟩,
    fun x => ?_⟩
  · exact congrArg (A v (r v x)) (funext₂ fun i q => congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i)
  push_cast
  refine (Fintype.sum_of_injective (fun (y : P → Fin n → Y) (v : V) (i : Fin n) (q : Def5 en v) => y q.1.1 i) ?_ _ _
    (fun z hz => ?_) fun y => ?_).symm
  · exact fun y y' h => funext₂ fun p i => congrArg (fun z => z (en p false) i ⟨(p, false), rfl⟩) h
  · by_contra h0
    have h8 : ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ := fun i => by
      by_contra h6
      exact right_ne_zero_of_mul h0 (prod_eq_zero (mem_univ i) (ite_eq_right h6))
    refine hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, ?_⟩
    funext v i ⟨⟨p, b⟩, hq⟩
    subst hq
    cases b
    exacts [rfl, h8 i p]
  · simp [powerOf, falseEqTrue]

end CoreLib.NSAbsSumMem.NSDef4

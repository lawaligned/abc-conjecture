module

public import Arithmetic.CoreLib.Networks.AbsProdImpPowerOfAbs
public import Arithmetic.CoreLib.Networks.SInfSmulEqSInf

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSSumMemLog
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section Sec31
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem existsImp13 (h : ExistsImpAndExistsImpTheoremImp S T) : ExistsImpAndExistsImpTheoremImp T S := ⟨h.2, h.1⟩

theorem existsImp20 {U : (∀ v, Z v) → ℚ} (h : ExistsImpAndExistsImpTheoremImp S T) (h' : ExistsImpAndExistsImpTheoremImp T U) : ExistsImpAndExistsImpTheoremImp S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem existsImp_tensorProd {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ExistsImpAndExistsImpTheoremImp S T) (h' : ExistsImpAndExistsImpTheoremImp S' T') :
    ExistsImpAndExistsImpTheoremImp (tensorProd S S') (tensorProd T T') := ⟨h.1.tensorProd h'.1, h.2.tensorProd h'.2⟩

theorem ne_zero32 (h : ExistsImpAndExistsImpTheoremImp S T) (hT : T ≠ 0) : S ≠ 0 := h.2.eq52.ne_zero14 hT

theorem fintypeDecidable23 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → Plane} {c : ℝ}
    (hT : FintypeDecidableEqNonempty G T y c) : FintypeDecidableEqNonempty G S y c :=
  (FintypeDecidableEqNonempty.extend2 (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end Sec31

def sumLogCardDefImp (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def ExistsImpFintypeImpExistsImp (T : (∀ v, X v) → ℚ) (y : V → Plane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (arg77 Wo : V → Type) (_ : ∀ v, Fintype (arg77 v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, arg77 v × Wo v) → ℚ),
    ExistsImpAndExistsImpTheoremImp O T ∧ ExistsImpZero O ord h ∧ ∀ G ∈ 𝒢, FintypeDecidableEqNonempty G O y (sumLogCardDefImp Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → Plane} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem ExistsImpFintypeImpExistsImp.congr (hS : ExistsImpFintypeImpExistsImp S y ord h j 𝒢) (e : ExistsImpAndExistsImpTheoremImp S T) : ExistsImpFintypeImpExistsImp T y ord h j 𝒢 :=
  let ⟨arg77, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨arg77, Wo, i₁, i₂, O, existsImp20 hO e, hc⟩

omit [DecidableEq V] in
private theorem sumLog_eq_gt_eq {Wo h6 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (h6 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, h6 v) : sumLogCardDefImp (fun v => Wo v × h6 v) = sumLogCardDefImp Wo + sumLogCardDefImp h6 := by
  rw [sumLogCardDefImp, sumLogCardDefImp, sumLogCardDefImp, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem ExistsImpFintypeImpExistsImp.tensorProd (hS : ExistsImpFintypeImpExistsImp S y ord h j 𝒢) (hT : ExistsImpFintypeImpExistsImp T y ord h' j' 𝒢) (hS0 : S ≠ 0) (h10 : T ≠ 0) :
    ExistsImpFintypeImpExistsImp (tensorProd S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨arg77, Wo, _, _, O, hO, hc, h8⟩ := hS
  obtain ⟨x2, h6, _, _, O', x3, hc', x4⟩ := hT
  have h0 := ne_zero32 hO hS0
  have x5 := ne_zero32 x3 h10
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 x5
  have he : ∀ z, fn59 O O' z = CoreLib.tensorProd O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, fn59 O O', existsImp20 (ExistsImpAndExistsImpTheoremImp.existsImp12 _ he) (existsImp_tensorProd hO x3),
    hc.fn59 hc', fun G hG => fintypeDecidable23 _ he ?_⟩
  rw [sumLog_eq_gt_eq (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (h8 G hG).tensorProd h0 x5 (x4 G hG)

def eqGtEq2 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem eqGt_eq_one {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    eqGtEq2 p M x = x.1 h := dite_eq_right h

instance fintypeImpInst (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_imp_eq_card {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem subsingleton_imp {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_imp_eq_one {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := subsingleton_imp h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem sumLog_eq_gt_imp (out : V → Prop) [DecidablePred out] :
    sumLogCardDefImp (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [sumLogCardDefImp, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with fn94
  · rw [card_imp_eq_card fn94]
  · simp [card_imp_eq_one fn94]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem existsImp_not_eq_or {U : Finset V} {s : V} (hs : s ∈ U) (h9 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    ExistsImpZero (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => allEq U fun v => eqGtEq2 _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if eqGtEq2 _ M (x v) = eqGtEq2 _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases fn94 : v = s ∨ v ∉ U
    · simp only [fn94, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 fn94
      simp only [eqGt_eq_one fn94, h1, h2 s (h9 v (not_not.1 hvU) hvs)]
  · by_cases fn94 : v = s ∨ v ∉ U
    · simp only [ite_eq_left fn94, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_imp_eq_one (not_not.2 fn94), Nat.cast_one]
    · simp only [ite_eq_right fn94, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 fn94).1),
        eqGt_eq_one fn94, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, allEq]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases fn94 : v = s ∨ v ∉ U
      · exact ite_eq_left fn94
      · rw [ite_eq_right fn94, ite_eq_left (hx v (not_not.1 (not_or.1 fn94).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem existsImp_allEq_eq_ord [Nonempty V] [Nonempty M] (h9 : Function.Injective ord) (U : Finset V) :
    ExistsImpFintypeImpExistsImp (allEq (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : allEq (A := M) U = allEq {t} := funext fun z => by simp [allEq, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this h9 {t} (singleton_nonempty t)
  obtain ⟨s, hs, x2⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, ExistsImpAndExistsImpTheoremImp.existsImp12 (fun v => eqGtEq2 _ M) fun _ => rfl,
    existsImp_not_eq_or hs fun v fn94 hvs => (x2 v fn94).lt_of_ne fun h => hvs (h9 h).symm,
    fun G _ => fintypeDecidable23 (fun v => eqGtEq2 _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, sumLog_eq_gt_imp (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact fintypeDecidable_allEq_eq_one G hU y

end unit

private theorem existsImp_aux_ord_zero [Nonempty V] (h9 : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, ExistsImpFintypeImpExistsImp (T i) y ord 0 0 𝒢) : ExistsImpFintypeImpExistsImp (aux3 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (existsImp_allEq_eq_ord (M := Unit) h9 ∅).congr (ExistsImpAndExistsImpTheoremImp.existsImp12 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [allEq, aux3]
  | succ m ih =>
    have h := (hT 0).tensorProd (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (aux_ne_zero fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (existsImp13 (ExistsImpAndExistsImpTheoremImp.existsImp12 (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem existsImp_ord_zero [Nonempty V] (h9 : Function.Injective ord) (z : FinImpFinsetFinImp V) : ExistsImpFintypeImpExistsImp z.fn161 y ord 0 0 𝒢 :=
  existsImp_aux_ord_zero h9 (fun _ => allEq_eq_ne_zero _) fun _ => existsImp_allEq_eq_ord h9 _

theorem injective_ord_and_ne (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v fn94 => by simp [fn94]⟩
  by_cases hu : u = t <;> by_cases fn94 : v = t <;> simp_all [Fin.ext_iff.symm]

theorem existsImp_ord (h9 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h8 : ∀ G ∈ 𝒢, FintypeDecidableEqNonempty G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : ExistsImpFintypeImpExistsImp S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (eqGtEq2 (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (eqGtEq2 _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases fn94 : v = t
      · subst fn94
        simpa [B] using hA x hx
      · simp [B, fn94]
    exact ⟨(eqGtEq2 _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := subsingleton_imp (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨ExistsImpEqGtDef.sub' e fun _ => rfl, ExistsImpEqGtDef.extend2 e he (fun _ => rfl) hrange⟩,
    existsImp7 h9 t ht (fun v fn94 => subsingleton_imp fn94 _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (FintypeDecidableEqNonempty.extend2 e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [sumLog_eq_gt_imp (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using h8 G hG

end CoreLib.Networks.NSSumMemLog

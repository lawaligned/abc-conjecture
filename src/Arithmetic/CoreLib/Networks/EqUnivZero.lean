module

public import Arithmetic.CoreLib.Networks.EqUnivFalse

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq3
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : ImpFintypeDecidableEq P B G)

def fn11 {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_prod_mul_eq {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (fn11 y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => fn11 y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => fn11 y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (fn11 y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : fn2 B Z W V X) (x : ∀ p, fn206 X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def absInlEq4 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, fn206 X (fun _ : Unit => Λ) p → fn206 Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem eq54 (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : fn2 B Z W V X} {T : fn2 B Z W V Y} (h : ∀ z w, LeSumProd A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact zero_le29 ..
  have hd : LeSumProd (absInlEq4 ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_prod_mul_eq (fun p => absInlEq4 _ A p (x p)) (x (.inr ())) (by simp [absInlEq4])
      fun b hb => by simp [absInlEq4, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := LeSumProd.powerOf_eq_sum_powerOf (absInlEq4 ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine le58 D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have fn99 := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (ite_eq_ite Iff.rfl)
  have key : S.powerOf n = ∑ j, fun z w => fn15 (fun v => L j (.inl v)) (T.powerOf n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (fn11 x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_prod_mul_eq (fun p => L j p (fn11 (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [fn99]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [fn99]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.powerOf n ≠ 0 := prodEq_ne_zero (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (sum_le7 ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : ImpZeroImp P}

theorem eq_gt_tensorProd_eq (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : fn2 B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorProd (T z w) U : fn2 B Z W V _) y = ψ.val T y + F.val (defSumLogStruct U y) := by
  have e : ψ.val (fn2.defTensorProdEq B U) y = F.val (defSumLogStruct U y) := hF U y
  rw [← e, ← ψ.mul y hT (defTensor_ne_zero_iff.2 hU)]
  exact eq397 ψ (Eq16.aux40 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (Eq16.aux40 (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def eqUnivZero (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem eqUniv_nonempty (m : ℕ) [NeZero m] (b b' : B) : (eqUnivZero m b b').Nonempty := by
  unfold eqUnivZero; split_ifs <;> simp

theorem eq_gt_eqUniv_eq (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (fn225 (fun _ : A => b) (eqUnivZero m b)) pos = ψ.I b pos * Real.log m := by
  rw [eq_sum_div_eq ψ _ pos (eqUniv_nonempty m b), sum_eq_single b (fun b' _ h => by simp [eqUnivZero, h]) (by simp)]
  congr 1
  · exact comp_eq ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [eqUnivZero]

theorem mem_and_eq {node : A → B} {arg65 : B → Finset M} {z w x} (h : fn225 node arg65 z w x ≠ 0) :
    (∀ b, z b ∈ arg65 b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem option_eq_gt_elim (hG : 0 < G) (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : fn2 B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    fn225 (fun _ : A => b) (eqUnivZero m b) z w fun a => x (some a)
  have hT : Eq16 T y (fn225 (fun _ : A => b) (eqUnivZero m b)) pos :=
    Eq16.aux40 (.refl _) id (Eq3.aux140 (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have h6 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := ne_zero_iff_exists.1 (ne_zero36 (fun _ : A => b) (eqUniv_nonempty m b))
    exact ne_zero_iff_exists.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := leSum_tensorProd_allEq_eq (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := eq54 ψ hG (S := fun z w => eq60 S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (mem_and_eq hx).2
      exact (this u).trans (this v).symm) y
  rw [eq_gt_tensorProd_eq ψ hF h6 (allEq_eq_ne_zero _), F.defSum_allEq_eq_gt, Fintype.card_fin, card_map, card_univ,
    F.eq265 (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : Eq16 (fun z w => tensorProd (fn225 (fun _ : Option A => b) (eqUnivZero m b) z w) (allEq (A := Fin m) S)) y
      (fun z w => eq60 S none (fun _ => id) (T z w)) y := by
    refine Eq16.aux40 (.refl _) id (Eq3.aux140 (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [tensorProd, eq60, T, fn225, allEq, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (ite_one_zero_eq ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have h8 := le196 ψ low
  rw [eq_gt_tensorProd_eq ψ hF (ne_zero36 _ (eqUniv_nonempty m b)) (allEq_eq_ne_zero _), eq_gt_eqUniv_eq, F.defSum_allEq_eq_gt,
    Fintype.card_fin, F.eq265 (y' := pos) (by ext p; simp [S, y])] at h8
  have up := le196 ψ hT
  rw [eq_gt_eqUniv_eq] at up
  linarith

theorem option_eq_gt_elim_le_add_option (hG : 0 < G) (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have field51 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (le63 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) field51
  have h := option_eq_gt_elim ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.zero_le8 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) [Nonempty M] (T : fn2 B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.zero_le22 ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := eqGt_eq_gt_one (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have oneLe7 : Eq16 T (Function.update y v q) (fun z w => eqGt18 none (H z w)) y' := by
    refine Eq16.aux40 (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [eqGt18, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have addLePow : Eq16 (fun z w => eqGt18 (some v) (H z w) : fn2 B Z W _ _) y' T y := by
    refine Eq16.aux40 (.refl _) id (Eq3.aux140 (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have oneLeField2 : Eq16 (fun z w => eqGt18 none (H z w) : fn2 B Z W _ _) y'
      (fun z w => tensorProd (eqGt18 (some v) (H z w)) (allEq (A := M) {some v, none})) y' :=
    Eq16.aux280 ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => eqGt18 (some v) (H z w) : fn2 B Z W _ _) ≠ 0 := fun h => (oneLe7.trans oneLeField2).ne_zero14 h0 (by
    funext z w x; simp only [tensorProd, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := le196 ψ (oneLe7.trans oneLeField2)
  rw [eq_gt_tensorProd_eq ψ hF h1 (allEq_eq_ne_zero _), F.allEq_eq] at this
  exact this.trans (add_le_add_left (le196 ψ addLePow) _)

theorem le_add_sum_log_card (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) [Nonempty M] (T : fn2 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s fn94 ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ fn94] at this
      rw [piecewise_insert, sum_insert fn94]
      linarith
  simpa using key univ

theorem le_add_sum (hF : ψ.ImpFintypeDecidableEqFintypeImp F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have field51 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := le_add_sum_log_card ψ hF (fn2.neImpEq b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [ImpFintypeDecidableEq.I, ImpFintypeDecidableEq.I, div_le_iff₀ field51, add_mul, div_mul_cancel₀ _ field51.ne']
  exact this

end CoreLib.Networks.NSEq3

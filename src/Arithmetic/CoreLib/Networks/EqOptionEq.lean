module

public import Arithmetic.CoreLib.Networks.FintypeImp
public import Arithmetic.CoreLib.Networks.EqGtEqExpMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq4
open Flat (halfPerimeter)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem le_exp_div (a : Network) : a.ex F G ≤ Real.exp (a.fn243 F / G) := by
  unfold Network.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem twistBy_le_exp_mul {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → Plane)
    (hG : 0 < G) {v : ℝ} (fn94 : halfPerimeter y ≤ v) : (Network.twistBy M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (le_exp_div F _).trans ?_
  rw [Network.twistBy_eq_halfPerimeter_mul]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem shift_eq (a : Network) (c : Plane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [Network.shift_eq3 F a h])).trans (ite_eq_right h).symm

theorem paired_eq_sum_eq (t u : LabelledNetwork A) (z : ∀ v, (paired s t u).X v) :
    (paired s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [paired, Network.up, eqEqEq, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem paired_eq_field_add {t u : LabelledNetwork A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (paired s t u).X v) :
    (paired s t u).fn149 z = t.field7 + u.field7 - s * Real.log (Fintype.card A) := by
  have : ∑ v, (paired s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [Network.fn149, this, zero_add]
  rfl

open Classical in
def eqEq21 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : LabelledNetwork M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  field7 := c

theorem oneEq_eqEq_eq_gt (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    OneEqOneZeroNe (eqEq21 M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem paired_eqEq_twistBy_paired {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (paired s (eqEq21 M q c) (eqEq21 M q' c')).Eq16
      ((Network.twistBy M (paired s (eqEq21 M q c) (eqEq21 M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine Network.Eq16.aux299 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, paired_eq_sum_eq]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((oneEq_eqEq_eq_gt M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (paired s (eqEq21 M q c) (eqEq21 M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((oneEq_eqEq_eq_gt M q c).zero _ _) ((oneEq_eqEq_eq_gt M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [paired_eq_field_add (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [Network.fn149, Network.up, Network.twistBy, eqEq21])

private theorem plane_mem_segment_zero {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : Plane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem paired_eqEq_sub_div {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (paired s (eqEq21 M q (-(γ / 2 * Real.log (Fintype.card M)))) (eqEq21 M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (Network.Eq16.le257 F (paired_eqEq_twistBy_paired q q' _ _) hG).trans ?_
  set P : Fin 4 → Plane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : Plane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (plane_mem_segment_zero ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : Plane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (plane_mem_segment_zero ha 0)
  have hV : halfPerimeter P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, halfPerimeter_zero_eq_sub hα hγ hs.le]
    have h₁ := (add_pow_div_mul (x := 0 - 0) hs).2
    have h₂ := (add_pow_div_mul (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [Network.eq_exp_div_mul]
  refine (mul_le_mul_of_nonneg_left (twistBy_le_exp_mul F M _ hG ((halfPerimeter_le_halfPerimeter _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [paired, eqEqEq, Network.up, eqEq21]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [paired, eqEqEq, Network.up, eqEq21]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def eqOptionEq (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → Plane) (c : ℝ) : LabelledNetwork Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  field7 := c

private theorem halfPerimeter_eq_gt_add {V : Type} [Fintype V] (y : V → Plane) (c : Plane) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    halfPerimeter (fun v => y v + c) ≤ Real.pi * R := by
  have := halfPerimeter_le_halfPerimeter_add y (fun _ => 0) hR fun v => by simpa using h v
  rwa [halfPerimeter_eq_gt_eq_zero, zero_add, ← halfPerimeter_eq_gt_add_eq_halfPerimeter y c] at this

theorem norm_eqOption_norm_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → Plane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(eqOptionEq M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem paired_eqOption_le_exp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → Plane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (paired s (eqOptionEq M q c) (eqOptionEq M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (paired s (eqOptionEq M q c) (eqOptionEq M q c)).Eq16
      (((Network.twistBy M fun l => (eqOptionEq M q c).d l + !₂[0, s]).mul
        (Network.twistBy M fun l => (eqOptionEq M q c).d l + 0)).up (2 * c)) := by
    refine Network.Eq16.aux299 id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, paired_eq_sum_eq, Fintype.sum_unique]
      rfl
    · rw [paired_eq_field_add (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [Network.fn149, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [Network.up, Network.twistBy, Network.mul, eqOptionEq, two_mul]
  refine (Network.Eq16.le257 F h hG).trans ?_
  rw [Network.eq_exp_div_mul, Network.mul_eq_mul7]
  have h₁ := fun c' => twistBy_le_exp_mul F M _ hG (halfPerimeter_eq_gt_add _ c' hR (norm_eqOption_norm_le (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (Network.zero_le14 _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem paired_pullback_eq_paired (e : B ≃ A) (t u : LabelledNetwork A) :
    (paired s (t.pullback e) (u.pullback e)).ex F G = (paired s t u).ex F G := by
  rw [← eqGt_unit_eq_gt, ← eqGt_unit_eq_gt, eqGt_eq_gt_pullback F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem piProd_zero_mul_piProd {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, LabelledNetwork (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, OneEqOneZeroNe (e i) (ψ i)) :
    (LabelledNetwork.piProd e).Eq16 (((e 0).mul (LabelledNetwork.piProd fun i : Fin q => e i.succ)).pullback (Fin.consEquiv M).symm) := by
  refine aux430 (OneEqOneZeroNe.piProd h) (((h 0).mul (OneEqOneZeroNe.piProd fun i : Fin q => h i.succ)).pullback _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).field7).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem paired_piProd_le_prod_paired (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, LabelledNetwork (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, OneEqOneZeroNe (t i) (ψ i)) (hu : ∀ i, OneEqOneZeroNe (u i) (ψ' i)) :
    (paired s (LabelledNetwork.piProd t) (LabelledNetwork.piProd u)).ex F G ≤ ∏ i, (paired s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, LabelledNetwork (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, OneEqOneZeroNe (e i) (ψ i)) →
        (LabelledNetwork.piProd e).Eq16 (LabelledNetwork.eqEq8 _) := fun h =>
      aux430 (OneEqOneZeroNe.piProd h) (OneEqOneZeroNe.eqEq8 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [LabelledNetwork.piProd, LabelledNetwork.eqEq8])
    refine (Network.Eq16.le257 F (paired2 (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [paired_eqEq_eq_one F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (Network.Eq16.le257 F (paired2 (piProd_zero_mul_piProd ht) (piProd_zero_mul_piProd hu)) hG).trans ?_
    rw [paired_pullback_eq_paired, paired_mul_eq_paired_mul_paired, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (Network.zero_le14 _ _ _)

end CoreLib.Networks.NSEq4

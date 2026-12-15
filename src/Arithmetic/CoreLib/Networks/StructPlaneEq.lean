module

public import Arithmetic.CoreLib.Networks.Network
public import Arithmetic.CoreLib.Networks.DefSumAddHalfPerimeterInsert
import Arithmetic.CoreLib.Networks.SSupLe
import Arithmetic.CoreLib.Networks.EqGtInlPredEqGt
import Arithmetic.CoreLib.Networks.SumExpEqDefEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)

def StructPlaneEq (F F' : Flat) : Prop := ∀ x : Struct33 Plane, F'.val x = F.val { x with y := fun v => zeroSubOne (x.y v) }

def Network.NeZeroImpMemEq (a : Network) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace Network
variable (F : Flat) {G : ℝ} {a b c : Network}

theorem zero_le14 (G : ℝ) (a : Network) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem eq_exp_div (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.fn243 F / G) := ite_eq_right h
theorem eq_zero48 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem le_mul_exp_div (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.fn243 F ≤ b.fn243 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (eq_zero48 F G h0).trans_le (mul_nonneg (zero_le14 F G b) (Real.exp_pos _).le)
  · rw [eq_exp_div F G h0, eq_exp_div F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem le136 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.fn243 F ≤ b.fn243 F) : a.ex F G ≤ b.ex F G := by
  simpa using le_mul_exp_div F hG (s := 0) (by simpa using h)

theorem aux237 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (eq_exp_div F G h).symm
theorem eq_pow_div (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : Network) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [eq_zero48 F G h0, eq_zero48 F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [eq_exp_div F G h0, eq_exp_div F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem eq_add5 (a : Network) (c : ℝ) : (a.up c).fn243 F = a.fn243 F + c := (add_assoc ..).symm
theorem eq_exp_div_mul (a : Network) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [eq_zero48 F G h0, eq_zero48 F G (a := a.up c) h0, mul_zero]
  · rw [eq_exp_div F G h0, eq_exp_div F G (a := a.up c) h0, eq_add5, add_div, Real.exp_add, mul_comm]

theorem Eq16.aux37 (a : Network) : a.Eq16 a := Relation.ReflTransGen.refl
theorem Eq16.trans (h : a.Eq16 b) (h' : b.Eq16 c) : a.Eq16 c := Relation.ReflTransGen.trans h h'
theorem Pred28.aux23 (h : a.Pred28 b) : a.Eq16 b := Relation.ReflTransGen.single h

theorem Eq16.aux299 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.fn149 z ≤ b.fn149 fun v => r v (z (h v))) : a.Eq16 b :=
  Pred28.aux23 (NS2.Pred28.aux299 h hy f r hT hw)
theorem Eq16.le276 (h : a.Eq16 b) (h0 : a.T ≠ 0) : a.fn243 F ≤ b.fn243 F := NS2.Eq16.le276 F h h0
theorem Eq16.le257 (h : a.Eq16 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  le136 F hG fun h0 => ⟨NS2.Eq16.ne_zero14 h h0, NS2.Eq16.le276 F h h0⟩
theorem sum3.le257 (h : a.sum3 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  le136 F hG fun h0 => ⟨NS2.sum3.ne_zero14 h h0, NS2.sum3.le276 F h h0⟩

theorem mul_eq_add2 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).fn243 F = a.fn243 F + b.fn243 F := NS2.mul_eq_add2 F ha hb
theorem mul_eq_mul7 (a b : Network) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [eq_zero48 F G ha, zero_mul]
    exact eq_zero48 F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [eq_zero48 F G hb, mul_zero]
    exact eq_zero48 F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [eq_exp_div F G ha, eq_exp_div F G hb, eq_exp_div F G (NS2.mul_ne_zero2 ha hb), mul_eq_add2 F ha hb, add_div,
    Real.exp_add]

theorem twistBy_eq_halfPerimeter_mul {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → Plane) :
    (twistBy M y).fn243 F = halfPerimeter y * Real.log (Fintype.card M) := by
  classical
  have hT : (twistBy M y).T = allEq (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← NS2.eq_halfPerimeter F, ← F.twistBy, ← eqGt_eq_defSum, ← ImpFintypeImp.sSup_zero_eq _ (allEq_eq_ne_zero _)]
  exact (add_zero _).trans (congrArg (fun T => (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero (X := fun _ => M) T 0) hT)

theorem eqDef_sum_le_sum {ι : Type} [Fintype ι] (a : Network) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : halfPerimeter a.y ≤ G) :
    (a.eqDefEqField (∑ i, T i)).ex F G ≤ ∑ i, (a.eqDefEqField (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (eq_zero48 F G (a := a.eqDefEqField _) h0).trans_le (sum_nonneg fun _ _ => zero_le14 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((eqGtG_nonneg F.toImpZeroImp a.y).exp_sSup_sum_div T a.wt ((NS2.eq_halfPerimeter F a.y).trans_le h) hG h0) (Real.exp_pos (a.field7 / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (eq_exp_div F G (a := a.eqDefEqField _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (eq_exp_div F G (a := a.eqDefEqField _) hi).symm
  · exact (eq_zero48 F G (a := a.eqDefEqField _) (not_not.1 hi)).symm

open Classical in
theorem sum_eqDef_eq_gt {M : Type} [Fintype M] (a : Network) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.NeZeroImpMemEq S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ halfPerimeter fun v : S => a.y v) :
    ∑ m, (a.eqDefEqField fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => eq_zero48 F G (funext fun x => ?_)).trans_le (zero_le14 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [eq_exp_div F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => eq_zero48 F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => eq_exp_div F G m.2).trans_le
    (NS2.sum_exp_eqDef_eq F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem le_mul_exp_halfPerimeter {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : Network) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.NeZeroImpMemEq S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → Plane) (hG : 0 < G) :
    (a.eq60 v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((halfPerimeter (Sum.elim (fun v : S => a.y v) q) - halfPerimeter fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  le_mul_exp_div F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, NS2.le_add_halfPerimeter_elim F a v₀ q c h0 S hc h₀⟩

theorem aux403 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : Network) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → Plane) : a.Eq16 (a.eq60 v₀ c q) := Pred28.aux23 (NS2.pred77 a v₀ c q)

theorem mul_exp_halfPerimeter_elim_sub_halfPerimeter {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : Network) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → Plane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfPerimeter (Sum.elim a.y q) - halfPerimeter a.y) * Real.log (Fintype.card M) / G) ≤
      (a.eq60 v₀ c q).ex F G := by
  rw [mul_comm, ← eq_exp_div_mul]
  refine le136 F hG fun h0 => ⟨NS2.Pred28.ne_zero14 (NS2.pred77 ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (eq_add5 ..).trans_le (NS2.add_halfPerimeter_elim_sub F a v₀ q c' ρ h0 hT hw hc)

theorem eqGt_eq_gt_le {M : Type} [Fintype M] (a : Network) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → Network)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.eqGtAddEqZero v₀ fun x => (Y (c x)).fn243 F).ex F G ≤ (a.eqRecEq v₀ c Y).ex F G :=
  le136 F hG fun h0 => ⟨NS2.eqRec_ne_zero v₀ c h0 hY, NS2.eqGt_eq_gt_le_eqRec F v₀ c h0 hY⟩

open Classical in
theorem eqRec_le_eqGt_eq_gt_mul_exp {M : Type} [Fintype M] (a : Network) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.NeZeroImpMemEq S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → Network) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.eqRecEq v₀ (c v₀) Y).ex F G ≤ (a.eqGtAddEqZero v₀ fun x => (Y (c v₀ x)).fn243 F).ex F G *
      Real.exp ((halfPerimeter (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - halfPerimeter fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (le_mul_exp_halfPerimeter F (a.eqGtAddEqZero v₀ fun x => (Y (c v₀ x)).fn243 F) S c hc h₀ _ hG)
  refine le_trans (le136 F hG fun h => ?_) ((NS2.eqGt_inl_pred_eqGt v₀ (c v₀) _ _).aux23.le257 F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := NS2.Pred28.ne_zero14 (NS2.pred77 a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, NS2.eqRec_le_eqGt_inl F v₀ (c v₀) h0 hY⟩

theorem eqField_one_sub_smul (a : Network) (y y' : a.V → Plane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.eqFieldEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.eqFieldEq y w c).ex F G ^ (1 - θ) * (a.eqFieldEq y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (zero_le14 ..) _) (Real.rpow_nonneg (zero_le14 ..) _))
  have h := (convexOn_univ_imp_plane F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.eqFieldEq y w c).ex F G = Real.exp (((eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem rescaleBy_eq_mul4 (hF : F.Pred35) (a : Network) {t : ℝ} (ht : 0 ≤ t) : (a.rescaleBy t).fn243 F = t * a.fn243 F :=
  (congrArg (· + t * a.field7) (eqGt_tov412880_eq_gt F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem rescaleBy_mul_eq (hF : F.Pred35) (a : Network) {t : ℝ} (ht : 0 < t) : (a.rescaleBy t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [eq_zero48 F G h0, eq_zero48 F _ (a := a.rescaleBy t) h0]
  · rw [eq_exp_div F G h0, eq_exp_div F _ (a := a.rescaleBy t) h0, rescaleBy_eq_mul4 F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem shift_eq3 (a : Network) (h : a.T ≠ 0) (c : Plane) : (a.shift c).fn243 F = a.fn243 F :=
  have _ := h
  congrArg (· + a.field7) (eqGt_tov412880_eq_gt_add_sSup_eq F a.y a.wt c)

theorem eq466 {F F' : Flat} (h : StructPlaneEq F F') (a : Network) : a.fn243 F' = a.aux27.fn243 F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (defSumLogStruct R a.y) = F.val (defSumLogStruct R fun v => zeroSubOne (a.y v)) := h _
  change _ = (eqGtG_nonneg F.toImpZeroImp fun v => zeroSubOne (a.y v)).sSupAbsExistsImpZero a.T a.wt + a.field7
  simp only [fn243, ImpFintypeImp.sSupAbsExistsImpZero, eqGt_eq_defSum, h1]
end Network

theorem pred_and_structPlane (F : Flat) (h : F.Pred35) : ∃ F' : Flat, F'.Pred35 ∧ StructPlaneEq F F' := pred_and_struct_plane F h
theorem StructPlaneEq.symm {F F' : Flat} (h : StructPlaneEq F F') : StructPlaneEq F' F := fun x => by
  have h2 (p : Plane) : zeroSubOne (zeroSubOne p) = p := by
    ext i
    fin_cases i <;> simp [zeroSubOne]
  simp only [h _, h2]

end CoreLib.Networks
